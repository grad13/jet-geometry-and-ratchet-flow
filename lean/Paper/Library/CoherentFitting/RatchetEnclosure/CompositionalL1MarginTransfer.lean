module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

/-!
# StructuralGenerality.Core: Compositional Anisotropic Margin Transfer & L1 Gain
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
open Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Coordinate-Free Multiclass Margin Algebra & Factor-1 `ℓ₁` Transfer -/
/-- Pairwise multiclass margin `z y - z c ≥ γ` against every competing class `c ≠ y`. -/
def HasClassMargin {C : Type*} (z : C → ℝ) (y : C) (γ : ℝ) : Prop :=
  ∀ c : C, c ≠ y → γ ≤ z y - z c
/-- Strict pairwise multiclass margin `z y - z c > γ` against every competing class `c ≠ y`. -/
def HasStrictClassMargin {C : Type*} (z : C → ℝ) (y : C) (γ : ℝ) : Prop :=
  ∀ c : C, c ≠ y → γ < z y - z c
/-- Margin-error indicator (`0` if strict `γ`-margin holds, `1` if `margin(z, y) ≤ γ`;
at `γ = 0`, `marginErrInd z y 0` is the exact `0–1` misclassification/tie indicator). -/
def marginErrInd {C : Type*} (z : C → ℝ) (y : C) (γ : ℝ) : ℝ :=
  open Classical in if HasStrictClassMargin z y γ then 0 else 1
lemma marginErrInd_bounds {C : Type*} (z : C → ℝ) (y : C) (γ : ℝ) :
    0 ≤ marginErrInd z y γ ∧ marginErrInd z y γ ≤ 1 := by
  unfold marginErrInd
  split_ifs <;> constructor <;> norm_num
lemma marginErrInd_eq_zero_of_strict {C : Type*} {z : C → ℝ} {y : C} {γ : ℝ}
    (h : HasStrictClassMargin z y γ) : marginErrInd z y γ = 0 := by
  simp [marginErrInd, h]
lemma marginErrInd_eq_one_of_not_strict {C : Type*} {z : C → ℝ} {y : C} {γ : ℝ}
    (h : ¬HasStrictClassMargin z y γ) : marginErrInd z y γ = 1 := by
  simp [marginErrInd, h]
/-- `ℓ_∞` logit perturbation `|z'_c - z_c| ≤ Δ` transfers margin `γ₀` to `γ₀ - 2 Δ`. -/
lemma linf_logit_perturbation_margin_transfer {C : Type*} {z z' : C → ℝ} {y : C} {γ₀ Δ : ℝ}
    (hmargin : HasClassMargin z y γ₀) (hΔ : ∀ c : C, |z' c - z c| ≤ Δ) :
    HasClassMargin z' y (γ₀ - 2 * Δ) := fun c hcy => by
  linarith [(abs_sub_le_iff.mp (hΔ y)).2, (abs_sub_le_iff.mp (hΔ c)).1, hmargin c hcy]
/-- **Factor-1 `ℓ₁` Logit Perturbation Margin Transfer**: Because `y` and `c ≠ y` are distinct
coordinates in `[Fintype C]`, `∑_k |z'_k - z_k| ≤ Δ` transfers margin `γ₀` to `γ₀ - Δ` (factor `1`). -/
theorem l1_logit_perturbation_factor_one_margin_transfer {C : Type*} [Fintype C] [DecidableEq C]
    {z z' : C → ℝ} {y : C} {γ₀ Δ : ℝ}
    (hmargin : HasClassMargin z y γ₀) (hl1 : ∑ c : C, |z' c - z c| ≤ Δ) :
    HasClassMargin z' y (γ₀ - Δ) ∧
      ∀ {γ_test : ℝ}, γ_test < γ₀ - Δ → HasStrictClassMargin z' y γ_test := by
  have hbase : HasClassMargin z' y (γ₀ - Δ) := fun c hcy => by
    have hpair : |z' y - z y| + |z' c - z c| ≤ Δ := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({y, c} : Finset C))
        (f := fun k => |z' k - z k|) (fun _ _ _ => abs_nonneg _)
      rw [Finset.sum_pair hcy.symm] at hsub
      exact hsub.trans hl1
    linarith [hmargin c hcy, hpair, neg_abs_le (z' y - z y), le_abs_self (z' c - z c)]
  exact ⟨hbase, fun hlt c hcy => lt_of_lt_of_le hlt (hbase c hcy)⟩

/-! ## Section 2 — Compositional Anisotropic Valley-to-Test Margin Transfer & Deep Stack Instance -/
/-- General compositional model `x ↦ upper (L₁ x + b₁)` separating the first-layer linear/additive
extractor `L₁` and bias `b₁` from an arbitrary nonlinear/biased upper network `upper`. -/
def compModel {X M₁ C : Type*} [AddCommGroup X] (L₁ : X →+ (M₁ → ℝ)) (b₁ : M₁ → ℝ)
    (upper : (M₁ → ℝ) → (C → ℝ)) (x : X) : C → ℝ :=
  upper (fun j => L₁ x j + b₁ j)
/-- **Master Theorem 1 (limit-purged Compositional Anisotropic Valley-to-Test Margin Transfer)**:
For any additive first-layer map `L₁`, arbitrary first-layer bias `b₁`, and `ℓ₁`-Lipschitz upper
composition `upper` (with gain `G ≥ 0`, independent of `L₁` and `b₁`):
1. Transverse displacements in `ker L₁` leave all output logits identically invariant;
2. Output `ℓ₁` drift factors as `G * ∑_j |L₁(x' - x)_j|` (all biases cancel identically);
3. Anchor margin `γ_tr` transfers across intra-valley variation `Δ_val` and transverse private
   variation `Δ_perp` to `γ_tr - Δ_val - Δ_perp` (zero covering nets or asymptotic limits). -/
theorem compositional_anisotropic_valley_test_margin_transfer
    {X M₁ C : Type*} [AddCommGroup X] [Fintype M₁] [Fintype C] [DecidableEq C]
    (L₁ : X →+ (M₁ → ℝ)) (b₁ : M₁ → ℝ) (upper : (M₁ → ℝ) → (C → ℝ)) {G : ℝ}
    (hupper : ∀ u' u : M₁ → ℝ, ∑ c : C, |upper u' c - upper u c| ≤ G * ∑ j : M₁, |u' j - u j|) :
    (∀ {x' x : X}, (∀ j : M₁, L₁ (x' - x) j = 0) →
      compModel L₁ b₁ upper x' = compModel L₁ b₁ upper x) ∧
    (∀ x' x : X, ∑ c : C, |compModel L₁ b₁ upper x' c - compModel L₁ b₁ upper x c| ≤
      G * ∑ j : M₁, |L₁ (x' - x) j|) ∧
    (∀ {x_anchor x_mid x_test : X} {y : C} {γ_tr Δ_val Δ_perp : ℝ},
      HasClassMargin (compModel L₁ b₁ upper x_anchor) y γ_tr →
      ∑ c : C, |compModel L₁ b₁ upper x_mid c - compModel L₁ b₁ upper x_anchor c| ≤ Δ_val →
      G * ∑ j : M₁, |L₁ (x_test - x_mid) j| ≤ Δ_perp →
      HasClassMargin (compModel L₁ b₁ upper x_test) y (γ_tr - Δ_val - Δ_perp) ∧
        ∀ {γ_test : ℝ}, γ_test < γ_tr - Δ_val - Δ_perp →
          HasStrictClassMargin (compModel L₁ b₁ upper x_test) y γ_test ∧
            marginErrInd (compModel L₁ b₁ upper x_test) y γ_test = 0) := by
  have hl1 : ∀ x' x : X, ∑ c : C, |compModel L₁ b₁ upper x' c - compModel L₁ b₁ upper x c| ≤
      G * ∑ j : M₁, |L₁ (x' - x) j| := fun x' x => by
    dsimp [compModel]
    refine (hupper _ _).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : L₁ (x' - x) j = L₁ x' j - L₁ x j := by rw [map_sub]; rfl
    rw [hsub]; congr 1; ring
  have hker : ∀ {x' x : X}, (∀ j : M₁, L₁ (x' - x) j = 0) →
      compModel L₁ b₁ upper x' = compModel L₁ b₁ upper x := fun {x' x} hk => by
    funext c
    have h0 : ∑ j : M₁, |L₁ (x' - x) j| = 0 := Finset.sum_eq_zero fun j _ => by rw [hk j, abs_zero]
    have hbd := hl1 x' x
    rw [h0, mul_zero] at hbd
    exact sub_eq_zero.mp (abs_nonpos_iff.mp
      ((Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ c)).trans hbd))
  refine ⟨hker, hl1, ?_⟩
  intro x_anchor x_mid x_test y γ_tr Δ_val Δ_perp htr hval hperp
  have htot : ∑ c : C, |compModel L₁ b₁ upper x_test c - compModel L₁ b₁ upper x_anchor c| ≤
      Δ_val + Δ_perp := by
    calc ∑ c : C, |compModel L₁ b₁ upper x_test c - compModel L₁ b₁ upper x_anchor c|
        ≤ ∑ c : C, (|compModel L₁ b₁ upper x_mid c - compModel L₁ b₁ upper x_anchor c| +
            |compModel L₁ b₁ upper x_test c - compModel L₁ b₁ upper x_mid c|) :=
          Finset.sum_le_sum fun c _ => by
            simpa [add_comm] using abs_sub_le (compModel L₁ b₁ upper x_test c)
              (compModel L₁ b₁ upper x_mid c) (compModel L₁ b₁ upper x_anchor c)
      _ = (∑ c : C, |compModel L₁ b₁ upper x_mid c - compModel L₁ b₁ upper x_anchor c|) +
            ∑ c : C, |compModel L₁ b₁ upper x_test c - compModel L₁ b₁ upper x_mid c| :=
          Finset.sum_add_distrib
      _ ≤ Δ_val + Δ_perp := add_le_add hval ((hl1 x_test x_mid).trans hperp)
  have ⟨hm, hstr⟩ := l1_logit_perturbation_factor_one_margin_transfer htr htot
  have heq : γ_tr - (Δ_val + Δ_perp) = γ_tr - Δ_val - Δ_perp := by ring
  rw [heq] at hm
  refine ⟨hm, fun {γ_test} hlt => ?_⟩
  have hs := hstr (by linarith : γ_test < γ_tr - (Δ_val + Δ_perp))
  exact ⟨hs, marginErrInd_eq_zero_of_strict hs⟩
/-- Matrix `ℓ₁ → ℓ₁` column operator norm `max_{col} ∑_r |W_{r, col}|`. -/
def matrixColL1Norm {R Col : Type*} [Fintype R] [Fintype Col] [DecidableEq Col]
    (W : Matrix R Col ℝ) : ℝ :=
  Finset.univ.fold max 0 (fun col : Col => ∑ r : R, |W r col|)
private lemma fold_max_zero_nonneg_and_le {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ) :
    0 ≤ S.fold max 0 f ∧ ∀ x ∈ S, f x ≤ S.fold max 0 f := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    refine ⟨le_max_of_le_right ih.1, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_max_left (f x) _
    · exact (ih.2 x hxs).trans (le_max_right (f a) _)
lemma matrixColL1Norm_nonneg {R Col : Type*} [Fintype R] [Fintype Col] [DecidableEq Col]
    (W : Matrix R Col ℝ) : 0 ≤ matrixColL1Norm W :=
  (fold_max_zero_nonneg_and_le Finset.univ _).1
lemma matrixColL1Norm_col_le {R Col : Type*} [Fintype R] [Fintype Col] [DecidableEq Col]
    (W : Matrix R Col ℝ) (col : Col) : (∑ r : R, |W r col|) ≤ matrixColL1Norm W :=
  (fold_max_zero_nonneg_and_le Finset.univ (fun c : Col => ∑ r : R, |W r c|)).2 col (Finset.mem_univ col)
/-- Single affine + `(M2)` layer `u ↦ Act.σ.(W u + b)` contracts `ℓ₁` differences with gain
`Act.L_σ * ‖W‖_{1→1}` independently of the bias vector `b`. -/
lemma affine_secant_layer_l1_le {R Col : Type*} [Fintype R] [Fintype Col] [DecidableEq Col]
    (W : Matrix R Col ℝ) (b : R → ℝ) (Act : OrderKJetMotherWavelet) (u' u : Col → ℝ) :
    ∑ r : R, |Act.σ ((∑ col : Col, W r col * u' col) + b r) -
        Act.σ ((∑ col : Col, W r col * u col) + b r)| ≤
      (Act.L_σ * matrixColL1Norm W) * ∑ col : Col, |u' col - u col| := by
  have hL : 0 ≤ Act.L_σ := Act.hL_pos.le
  calc ∑ r : R, |Act.σ ((∑ col : Col, W r col * u' col) + b r) -
          Act.σ ((∑ col : Col, W r col * u col) + b r)|
      ≤ ∑ r : R, Act.L_σ * |∑ col : Col, W r col * (u' col - u col)| :=
        Finset.sum_le_sum fun r _ => (Act.hσ_lip _ _).trans_eq (by
          congr 2; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring)
    _ ≤ ∑ r : R, Act.L_σ * ∑ col : Col, |W r col| * |u' col - u col| :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          ((Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun col _ => abs_mul _ _))) hL
    _ = Act.L_σ * ∑ col : Col, (∑ r : R, |W r col|) * |u' col - u col| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun col _ => (Finset.sum_mul _ _ _).symm
    _ ≤ Act.L_σ * ∑ col : Col, matrixColL1Norm W * |u' col - u col| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun col _ =>
          mul_le_mul_of_nonneg_right (matrixColL1Norm_col_le W col) (abs_nonneg _)) hL
    _ = (Act.L_σ * matrixColL1Norm W) * ∑ col : Col, |u' col - u col| := by
        rw [← Finset.mul_sum, mul_assoc]
/-- Arbitrary-depth upper multilayer stack with unrestricted per-layer biases and `(M2)` activations. -/
structure UpperLayerData (d_in d_out : ℕ) where
  (W : Matrix (Fin d_out) (Fin d_in) ℝ) (b : Fin d_out → ℝ) (act : OrderKJetMotherWavelet)
/-- Inductive evaluation of an arbitrary-depth (`depth : ℕ`) upper stack on hidden state `u`. -/
def evalUpperStack : {depth : ℕ} → (widths : Fin (depth + 1) → ℕ) →
    ((k : Fin depth) → UpperLayerData (widths k.castSucc) (widths k.succ)) →
    (Fin (widths 0) → ℝ) → (Fin (widths (Fin.last depth)) → ℝ)
  | 0, _, _, u => u
  | d + 1, widths, layers, u =>
      let L0 := layers 0
      let u1 : Fin (widths 1) → ℝ := fun r =>
        L0.act.σ ((∑ col : Fin (widths 0), L0.W r col * u col) + L0.b r)
      evalUpperStack (fun i : Fin (d + 1) => widths i.succ) (fun k : Fin d => layers k.succ) u1
/-- Product upper-layer `ℓ₁` operator gain `∏_{k=1}^{depth} L_{σ,k} ‖W_k‖_{1→1}` (bias-independent). -/
def upperStackL1Gain {depth : ℕ} {widths : Fin (depth + 1) → ℕ}
    (layers : (k : Fin depth) → UpperLayerData (widths k.castSucc) (widths k.succ)) : ℝ :=
  ∏ k : Fin depth, ((layers k).act.L_σ * matrixColL1Norm (layers k).W)
/-- **Proposition (Arbitrary-Depth Multilayer `ℓ₁` Gain Factorization with Unrestricted Biases)**:
Every depth-`depth` stack of `(M2)` `OrderKJetMotherWavelet` layers satisfies Master Theorem 1's
`upper` hypothesis with gain `upperStackL1Gain layers`. -/
theorem arbitraryDepth_upperStack_l1_le {depth : ℕ} (widths : Fin (depth + 1) → ℕ)
    (layers : (k : Fin depth) → UpperLayerData (widths k.castSucc) (widths k.succ))
    (u' u : Fin (widths 0) → ℝ) :
    ∑ c : Fin (widths (Fin.last depth)),
        |evalUpperStack widths layers u' c - evalUpperStack widths layers u c| ≤
      upperStackL1Gain layers * ∑ j : Fin (widths 0), |u' j - u j| := by
  induction depth with
  | zero =>
    dsimp [evalUpperStack, upperStackL1Gain]
    simp
  | succ d ih =>
    dsimp [evalUpperStack]
    let widths' : Fin (d + 1) → ℕ := fun i => widths i.succ
    let layers' : (k : Fin d) → UpperLayerData (widths' k.castSucc) (widths' k.succ) := fun k => layers k.succ
    let g0 : ℝ := (layers 0).act.L_σ * matrixColL1Norm (layers 0).W
    let gtail : ℝ := upperStackL1Gain (widths := widths') layers'
    have htail := ih widths' layers'
      (fun r => (layers 0).act.σ ((∑ col : Fin (widths 0), (layers 0).W r col * u' col) + (layers 0).b r))
      (fun r => (layers 0).act.σ ((∑ col : Fin (widths 0), (layers 0).W r col * u col) + (layers 0).b r))
    change _ ≤ gtail * _ at htail
    have hhead : _ ≤ g0 * _ := affine_secant_layer_l1_le (layers 0).W (layers 0).b (layers 0).act u' u
    have htail_nn : 0 ≤ gtail := Finset.prod_nonneg fun (k : Fin d) _ =>
      mul_nonneg (layers k.succ).act.hL_pos.le (matrixColL1Norm_nonneg _)
    have hprod : upperStackL1Gain layers = g0 * gtail := Fin.prod_univ_succ _
    rw [hprod]; exact (htail.trans (mul_le_mul_of_nonneg_left hhead htail_nn)).trans_eq (by rw [← mul_assoc, mul_comm gtail g0]; rfl)

/-! ## Section 3 — Adjoint Backprop Sensitivity Duality & Pre-Memorization Transverse Drift -/
/-- **Adjoint Sensitivity Duality (`‖Wᵀ‖_{∞→∞} = ‖W‖_{1→1}`)**: Reverse-mode backpropagation
bounds upstream `ℓ_∞` sensitivity by the exact same `matrixColL1Norm W` factor `1`. -/
theorem adjoint_backprop_linf_le_colL1Norm {R Col : Type*} [Fintype R] [Fintype Col] [DecidableEq Col]
    (W : Matrix R Col ℝ) (s : Col → ℝ) (δ_next : R → ℝ) {L_σ M_next : ℝ}
    (hM : 0 ≤ M_next) (hs : ∀ col : Col, |s col| ≤ L_σ) (hδ : ∀ r : R, |δ_next r| ≤ M_next)
    (col : Col) :
    |s col * ∑ r : R, W r col * δ_next r| ≤ (L_σ * matrixColL1Norm W) * M_next := by
  have hL : 0 ≤ L_σ := (abs_nonneg (s col)).trans (hs col)
  rw [abs_mul]
  have hsum : |∑ r : R, W r col * δ_next r| ≤ matrixColL1Norm W * M_next := by
    calc |∑ r : R, W r col * δ_next r|
        ≤ ∑ r : R, |W r col| * M_next :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hδ r) (abs_nonneg _))
      _ = (∑ r : R, |W r col|) * M_next := (Finset.sum_mul _ _ _).symm
      _ ≤ matrixColL1Norm W * M_next := mul_le_mul_of_nonneg_right (matrixColL1Norm_col_le W col) hM
  exact (mul_le_mul (hs col) hsum (abs_nonneg _) hL).trans_eq (mul_assoc _ _ _).symm
/-- **Pre-Memorization Finite-Horizon Transverse Drift Bound**: Over `T` finite-step updates
`w_{t+1} = w_t - η g_t` with adjoint sensitivity `|δ_{t,s}| ≤ G_upper` and transverse sample
projection `|⟨x_{t,s}, ξ⟩| ≤ ε_perp`, first-layer response along `ξ` stays bounded by
`|⟨w_0, ξ⟩| + T η G_upper ε_perp` (staying small at Simplicity stopping `T(ε_goal) ≪ M_hor`). -/
theorem finite_horizon_transverse_drift_le {D B : Type*} [Fintype D] [Fintype B] [Nonempty B]
    (w : ℕ → D → ℝ) (ξ : D → ℝ) (δ_sens : ℕ → B → ℝ) (x_batch : ℕ → B → D → ℝ)
    {η G_upper ε_perp : ℝ} (hη : 0 ≤ η) (hG : 0 ≤ G_upper)
    (hstep : ∀ (t : ℕ) (d : D),
      w (t + 1) d = w t d - η * ((Fintype.card B : ℝ)⁻¹ * ∑ s : B, δ_sens t s * x_batch t s d))
    (hsens : ∀ (t : ℕ) (s : B), |δ_sens t s| ≤ G_upper)
    (hperp : ∀ (t : ℕ) (s : B), |∑ d : D, x_batch t s d * ξ d| ≤ ε_perp) (T : ℕ) :
    |∑ d : D, w T d * ξ d| ≤ |∑ d : D, w 0 d * ξ d| + (T : ℝ) * η * G_upper * ε_perp := by
  have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hε_nn : 0 ≤ ε_perp := (abs_nonneg _).trans (hperp 0 (Classical.arbitrary B))
  induction T with
  | zero => simp
  | succ t ih =>
    have hdiff : (∑ d : D, w (t + 1) d * ξ d) = (∑ d : D, w t d * ξ d) -
        η * ((Fintype.card B : ℝ)⁻¹ * ∑ s : B, δ_sens t s * ∑ d : D, x_batch t s d * ξ d) := by
      simp_rw [hstep t, sub_mul, Finset.sum_sub_distrib]
      congr 1
      calc ∑ d : D, (η * ((Fintype.card B : ℝ)⁻¹ * ∑ s : B, δ_sens t s * x_batch t s d)) * ξ d
          = ∑ d : D, ∑ s : B, η * ((Fintype.card B : ℝ)⁻¹ * (δ_sens t s * (x_batch t s d * ξ d))) :=
            Finset.sum_congr rfl fun d _ => by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun s _ => by ring
        _ = ∑ s : B, ∑ d : D, η * ((Fintype.card B : ℝ)⁻¹ * (δ_sens t s * (x_batch t s d * ξ d))) :=
            Finset.sum_comm
        _ = η * ((Fintype.card B : ℝ)⁻¹ * ∑ s : B, δ_sens t s * ∑ d : D, x_batch t s d * ξ d) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hbatch_bd : |∑ s : B, δ_sens t s * ∑ d : D, x_batch t s d * ξ d| ≤
        (Fintype.card B : ℝ) * (G_upper * ε_perp) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (g := fun _ : B => G_upper * ε_perp) fun s _ => by
          rw [abs_mul]
          exact mul_le_mul (hsens t s) (hperp t s) (abs_nonneg _) hG).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
    have hinc : |η * ((Fintype.card B : ℝ)⁻¹ * ∑ s : B, δ_sens t s * ∑ d : D, x_batch t s d * ξ d)| ≤
        η * G_upper * ε_perp := by
      rw [abs_mul, abs_mul, abs_of_nonneg hη, abs_of_pos (inv_pos.mpr hB_pos)]
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hbatch_bd (inv_pos.mpr hB_pos).le) hη
      have hc : η * ((Fintype.card B : ℝ)⁻¹ * ((Fintype.card B : ℝ) * (G_upper * ε_perp))) =
          η * G_upper * ε_perp := by field_simp [hB_pos.ne']
      linarith
    rw [hdiff]
    have htri := (abs_sub (∑ d : D, w t d * ξ d) _).trans (add_le_add ih hinc)
    push_cast
    linarith

end
end Paper.Library.CoherentFitting.RatchetEnclosure.NetFreeValleyTestGeneralization
