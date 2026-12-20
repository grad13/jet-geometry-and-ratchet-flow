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
# Paper.Library.JetGeometry.DiscreteDifferences — Smoothness-Free Higher-Order Discrete Differences

Reusable smoothness-free discrete difference operators (`delta3`, affine-cube virtual vertices
`y110`..`y111_2`, quadratic-defect cross-interaction `Phi_def`) and basic algebraic identities for
`delta1`, `delta2`, and `y11_tilde` from `Paper.Definition.ModelAxioms.M1_RedundantJetFiber`.
-/

namespace Paper.Library.JetGeometry.DiscreteDifferences

open Paper.Definition.ModelAxioms.M1_RedundantJetFiber

@[expose] public section
noncomputable section
set_option autoImplicit false

lemma y11_tilde_eq {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u v x : U) :
    y11_tilde g u v x = g (x + u) + g (x + v) - g x := by
  unfold y11_tilde delta1
  abel

lemma sub_y11_tilde_eq_delta2 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u v x : U) :
    g (x + u + v) - y11_tilde g u v x = delta2 g u v x := by
  unfold y11_tilde delta1 delta2
  abel

/-- Third-order discrete mixed difference `δ³_{u,v,w} h(x) = δ²_{u,v} h(x + w) - δ²_{u,v} h(x)`. -/
def delta3 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (h : U → V) (u v w x : U) : V :=
  delta2 h u v (x + w) - delta2 h u v x

lemma delta3_eq {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (h : U → V) (u v w x : U) :
    delta3 h u v w x =
      h (x + u + v + w) - h (x + u + v) - h (x + u + w) - h (x + v + w) +
        h (x + u) + h (x + v) + h (x + w) - h x := by
  unfold delta3 delta2
  have h1 : x + w + u + v = x + u + v + w := by abel
  have h2 : x + w + u = x + u + w := by abel
  have h3 : x + w + v = x + v + w := by abel
  rw [h1, h2, h3]; abel

lemma delta2_zero_left {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (b y : V) : delta2 f 0 b y = 0 := by
  unfold delta2; simp only [add_zero]; abel

lemma delta2_zero_right {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (a y : V) : delta2 f a 0 y = 0 := by
  unfold delta2; simp only [add_zero]; abel

lemma delta3_zero_left {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (b c y : V) : delta3 f 0 b c y = 0 := by
  rw [delta3_eq]; simp only [add_zero]; abel

/-- Virtual `(1,1,0)` face parallelogram vertex `ỹ₁₁₀ = ỹ₁₁(g; u, v, x)`. -/
def y110 {U V : Type*} [AddCommGroup U] [AddCommGroup V] (g : U → V) (u v x : U) : V :=
  y11_tilde g u v x

/-- Virtual `(1,0,1)` face parallelogram vertex `ỹ₁₀₁ = ỹ₁₁(g; u, w, x)`. -/
def y101 {U V : Type*} [AddCommGroup U] [AddCommGroup V] (g : U → V) (u w x : U) : V :=
  y11_tilde g u w x

/-- Virtual `(0,1,1)` face parallelogram vertex `ỹ₀₁₁ = ỹ₁₁(g; v, w, x)`. -/
def y011 {U V : Type*} [AddCommGroup U] [AddCommGroup V] (g : U → V) (v w x : U) : V :=
  y11_tilde g v w x

/-- First-order affine-cube vertex `ỹ₁₁₁⁽¹⁾ = g(x) + δ_u g(x) + δ_v g(x) + δ_w g(x)`. -/
def y111_1 {U V : Type*} [AddCommGroup U] [AddCommGroup V] (g : U → V) (u v w x : U) : V :=
  g x + delta1 g u x + delta1 g v x + delta1 g w x

/-- Second-order defect-corrected cube vertex `ỹ₁₁₁⁽²⁾`. -/
def y111_2 {U V : Type*} [AddCommGroup U] [AddCommGroup V] (g : U → V) (u v w x : U) : V :=
  y111_1 g u v w x + delta2 g u v x + delta2 g u w x + delta2 g v w x

lemma sub_y111_2_eq_delta3 {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    (g : U → V) (u v w x : U) :
    g (x + u + v + w) - y111_2 g u v w x = delta3 g u v w x := by
  rw [delta3_eq]; unfold y111_2 y111_1 delta2 delta1; abel

/-- Finite-step quadratic-defect cross-interaction term `Φ_def`:
`δ²_{D_uv + D_uw, D_vw} f(ỹ₁₁₁⁽¹⁾) + δ²_{D_uv, D_uw} f(ỹ₁₁₁⁽¹⁾)`. -/
def Phi_def {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (g : U → V) (u v w x : U) : W :=
  delta2 f (delta2 g u v x + delta2 g u w x) (delta2 g v w x) (y111_1 g u v w x) +
    delta2 f (delta2 g u v x) (delta2 g u w x) (y111_1 g u v w x)

lemma Phi_def_eq_raw {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (g : U → V) (u v w x : U) :
    Phi_def f g u v w x =
      f (y111_2 g u v w x) - f (y111_1 g u v w x + delta2 g u v x) -
        f (y111_1 g u v w x + delta2 g u w x) - f (y111_1 g u v w x + delta2 g v w x) +
        (f (y111_1 g u v w x) + f (y111_1 g u v w x)) := by
  have hd2 (a b y : V) : delta2 f a b y = f (y + a + b) - f (y + a) - f (y + b) + f y := rfl
  unfold Phi_def; rw [hd2, hd2]
  have h1 : y111_1 g u v w x + (delta2 g u v x + delta2 g u w x) + delta2 g v w x =
      y111_2 g u v w x := by unfold y111_2; abel
  have h2 : y111_1 g u v w x + (delta2 g u v x + delta2 g u w x) =
      y111_1 g u v w x + delta2 g u v x + delta2 g u w x := by abel
  rw [h1, h2]; abel

lemma Phi_def_eq_delta3 {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : V → W) (g : U → V) (u v w x : U) :
    Phi_def f g u v w x =
      delta3 f (delta2 g u v x) (delta2 g u w x) (delta2 g v w x) (y111_1 g u v w x) +
        delta2 f (delta2 g u v x) (delta2 g u w x) (y111_1 g u v w x) +
        delta2 f (delta2 g u v x) (delta2 g v w x) (y111_1 g u v w x) +
        delta2 f (delta2 g u w x) (delta2 g v w x) (y111_1 g u v w x) := by
  rw [Phi_def_eq_raw, delta3_eq f]
  have hd2 (a b y : V) : delta2 f a b y = f (y + a + b) - f (y + a) - f (y + b) + f y := rfl
  rw [hd2, hd2, hd2]
  have htop : y111_1 g u v w x + delta2 g u v x + delta2 g u w x + delta2 g v w x =
      y111_2 g u v w x := by unfold y111_2; abel
  rw [htop]; abel

end
end
end Paper.Library.JetGeometry.DiscreteDifferences
