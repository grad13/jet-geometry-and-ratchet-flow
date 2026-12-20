module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
import Mathlib.Tactic

/-!
# Paper.Library.JetGeometry.Jet3Monoid — Third-Jet Composition Monoid & Depth-`L` Propagators

Reusable 3-jet algebraic primitives for Chapter 4:
- `Jet3`, `idJet3`, `compJet3`, associativity, and two-sided unit laws;
- `chainJet3`, prefix/suffix 1-jet propagators `jet1Below` / `jet1Above`,
  `jet3ChannelCount`, and the `Fin L` 2-jet expansion `chainJet3_Q_eq_sum`.
-/

namespace Paper.Library.JetGeometry.Jet3Monoid

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber
open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: 3-Jet Structure, Identity, and Canonical 5-Term Composition -/

/-- A 3-jet `(J, Q, C)` from `V` to `W` consisting of a linear first jet `J`, a bilinear
second jet `Q`, and a trilinear third jet `C`. -/
structure Jet3 (V W : Type*) [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W] where
  J : V →ₗ[ℝ] W
  Q : V →ₗ[ℝ] V →ₗ[ℝ] W
  C : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W

lemma jet3_ext {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]
    {a b : Jet3 V W} (hJ : a.J = b.J) (hQ : a.Q = b.Q) (hC : a.C = b.C) : a = b := by
  cases a; cases b; cases hJ; cases hQ; cases hC; rfl

/-- Identity 3-jet `(LinearMap.id, 0, 0)` on `V`. -/
def idJet3 (V : Type*) [AddCommGroup V] [Module ℝ V] : Jet3 V V where
  J := LinearMap.id
  Q := 0
  C := 0

@[simp] lemma idJet3_J (V : Type*) [AddCommGroup V] [Module ℝ V] :
    (idJet3 V).J = LinearMap.id := rfl

@[simp] lemma idJet3_Q (V : Type*) [AddCommGroup V] [Module ℝ V] :
    (idJet3 V).Q = 0 := rfl

@[simp] lemma idJet3_C (V : Type*) [AddCommGroup V] [Module ℝ V] :
    (idJet3 V).C = 0 := rfl

/-- Canonical 5-term 3-jet composition `(J2, Q2, C2) ∘₃ (J1, Q1, C1)` using the canonical
slot convention `Q2 (Q1 u1 u2) (J1 u3) + Q2 (Q1 u1 u3) (J1 u2) + Q2 (Q1 u2 u3) (J1 u1)`. -/
def compJet3 {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (f : Jet3 V W) (g : Jet3 U V) : Jet3 U W where
  J := f.J.comp g.J
  Q :=
    { toFun := fun u1 =>
        { toFun := fun u2 => f.Q (g.J u1) (g.J u2) + f.J (g.Q u1 u2)
          map_add' := fun u2₁ u2₂ => by simp only [map_add]; abel
          map_smul' := fun c u2 => by simp only [map_smul, RingHom.id_apply, smul_add] }
      map_add' := fun u1₁ u1₂ => by
        ext u2; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel
      map_smul' := fun c u1 => by
        ext u2
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply, smul_add] }
  C :=
    { toFun := fun u1 =>
        { toFun := fun u2 =>
            { toFun := fun u3 =>
                f.C (g.J u1) (g.J u2) (g.J u3) +
                  f.Q (g.Q u1 u2) (g.J u3) +
                  f.Q (g.Q u1 u3) (g.J u2) +
                  f.Q (g.Q u2 u3) (g.J u1) +
                  f.J (g.C u1 u2 u3)
              map_add' := fun u3₁ u3₂ => by
                simp only [map_add, LinearMap.add_apply]; abel
              map_smul' := fun c u3 => by
                simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add] }
          map_add' := fun u2₁ u2₂ => by
            ext u3; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel
          map_smul' := fun c u2 => by
            ext u3
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
              RingHom.id_apply, smul_add] }
      map_add' := fun u1₁ u1₂ => by
        ext u2 u3
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel
      map_smul' := fun c u1 => by
        ext u2 u3
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          RingHom.id_apply, smul_add] }

@[simp] lemma compJet3_J {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (f : Jet3 V W) (g : Jet3 U V) :
    (compJet3 f g).J = f.J.comp g.J := rfl

@[simp] lemma compJet3_Q {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (f : Jet3 V W) (g : Jet3 U V) (u1 u2 : U) :
    (compJet3 f g).Q u1 u2 = f.Q (g.J u1) (g.J u2) + f.J (g.Q u1 u2) := rfl

@[simp] lemma compJet3_C {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℝ U] [Module ℝ V] [Module ℝ W]
    (f : Jet3 V W) (g : Jet3 U V) (u1 u2 u3 : U) :
    (compJet3 f g).C u1 u2 u3 =
      f.C (g.J u1) (g.J u2) (g.J u3) +
        f.Q (g.Q u1 u2) (g.J u3) +
        f.Q (g.Q u1 u3) (g.J u2) +
        f.Q (g.Q u2 u3) (g.J u1) +
        f.J (g.C u1 u2 u3) := rfl

lemma compJet3_assoc {U V W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ U] [Module ℝ V] [Module ℝ W] [Module ℝ Z]
    (f : Jet3 W Z) (g : Jet3 V W) (h : Jet3 U V) :
    compJet3 (compJet3 f g) h = compJet3 f (compJet3 g h) := by
  apply jet3_ext
  · ext u; rfl
  · ext u1 u2
    simp only [compJet3_Q, compJet3_J, LinearMap.comp_apply, map_add]; abel
  · ext u1 u2 u3
    simp only [compJet3_C, compJet3_Q, compJet3_J, LinearMap.comp_apply, map_add,
      LinearMap.add_apply]; abel

lemma compJet3_id_left {U V : Type*}
    [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (a : Jet3 U V) : compJet3 (idJet3 V) a = a := by
  apply jet3_ext
  · ext u; rfl
  · ext u1 u2; simp [idJet3]
  · ext u1 u2 u3; simp [idJet3]

lemma compJet3_id_right {U V : Type*}
    [AddCommGroup U] [AddCommGroup V] [Module ℝ U] [Module ℝ V]
    (a : Jet3 U V) : compJet3 a (idJet3 U) = a := by
  apply jet3_ext
  · ext u; rfl
  · ext u1 u2; simp [idJet3]
  · ext u1 u2 u3; simp [idJet3]

/-! ## Section 2: Depth-`L` Composite 3-Jet & 1-Jet Propagators -/

/-- Depth-`L` composite 3-jet `(f_{L-1} ∘₃ ⋯ ∘₃ f₀)` on a real vector space `V`. -/
def chainJet3 {V : Type*} [AddCommGroup V] [Module ℝ V] :
    (L : ℕ) → (Fin L → Jet3 V V) → Jet3 V V
  | 0, _ => idJet3 V
  | L + 1, layers => compJet3 (layers (Fin.last L)) (chainJet3 L (fun i => layers i.castSucc))

/-- Prefix 1-jet propagator `P_{l:0} = J_{l-1} ∘ ⋯ ∘ J₀` entering layer `l : Fin L`. -/
def jet1Below {V : Type*} [AddCommGroup V] [Module ℝ V] :
    {L : ℕ} → (Fin L → Jet3 V V) → Fin L → (V →ₗ[ℝ] V)
  | 0, _, l => Fin.elim0 l
  | L + 1, layers, l =>
      Fin.lastCases ((chainJet3 L (fun i => layers i.castSucc)).J)
        (fun i => jet1Below (fun j => layers j.castSucc) i) l

/-- Suffix 1-jet propagator `P_{L:l+1} = J_{L-1} ∘ ⋯ ∘ J_{l+1}` leaving layer `l : Fin L`. -/
def jet1Above {V : Type*} [AddCommGroup V] [Module ℝ V] :
    {L : ℕ} → (Fin L → Jet3 V V) → Fin L → (V →ₗ[ℝ] V)
  | 0, _, l => Fin.elim0 l
  | L + 1, layers, l =>
      Fin.lastCases LinearMap.id
        (fun i => (layers (Fin.last L)).J.comp (jet1Above (fun j => layers j.castSucc) i)) l

/-- Formal 3-jet channel count recursion (`1` single-layer `C` + `3 * L` two-layer `Q(Q_l, ·)`). -/
def jet3ChannelCount : ℕ → ℕ
  | 0 => 0
  | L + 1 => jet3ChannelCount L + 1 + 3 * L

lemma jet3ChannelCount_eq_choose (L : ℕ) :
    jet3ChannelCount L = L + 3 * Nat.choose L 2 := by
  induction L with
  | zero => rfl
  | succ L ih =>
      have hc : Nat.choose (L + 1) 2 = L + Nat.choose L 2 := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]
      rw [jet3ChannelCount, ih, hc]; omega

lemma jet1Above_comp_J_comp_jet1Below {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ∀ (L : ℕ) (layers : Fin L → Jet3 V V) (l : Fin L),
      (jet1Above layers l).comp ((layers l).J.comp (jet1Below layers l)) = (chainJet3 L layers).J
  | 0, _, l => Fin.elim0 l
  | L + 1, layers, l => by
      refine Fin.lastCases ?_ (fun i => ?_) l
      · simp [jet1Above, jet1Below, chainJet3]
      · ext v
        have ih := congrArg (fun M => M v)
          (jet1Above_comp_J_comp_jet1Below L (fun j => layers j.castSucc) i)
        simpa [jet1Above, jet1Below, chainJet3] using congrArg ((layers (Fin.last L)).J) ih

lemma chainJet3_Q_eq_sum {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ∀ (L : ℕ) (layers : Fin L → Jet3 V V) (u1 u2 : V),
      (chainJet3 L layers).Q u1 u2 =
        ∑ l : Fin L,
          jet1Above layers l ((layers l).Q (jet1Below layers l u1) (jet1Below layers l u2))
  | 0, _, _, _ => by simp [chainJet3]
  | L + 1, layers, u1, u2 => by
      rw [Fin.sum_univ_castSucc]
      simp only [chainJet3, compJet3_Q,
        chainJet3_Q_eq_sum L (fun j => layers j.castSucc) u1 u2, map_sum,
        jet1Above, jet1Below, Fin.lastCases_castSucc, Fin.lastCases_last,
        LinearMap.id_apply, LinearMap.comp_apply]
      exact add_comm _ _

end
end
end Paper.Library.JetGeometry.Jet3Monoid
