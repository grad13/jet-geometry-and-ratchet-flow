module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Paper.Library.LimitPurged.ForgetfulProjection

Algebraic foundations for §19.1 (abelianization kernel & finite-window separation):
1. `TruncTensorTwo P`, surjective `forgetfulContinuumProj` (`π_GF : (S, C) ↦ S`), central
   kernel `{0} × (Sym ⊕ Skew)`, Frobenius orthogonality `⟨Sym, Skew⟩_F = 0`, exact commutator
   subgroup `[T^(2), T^(2)] = {0} × Skew ⊊ ker π_GF`, and no left inverse when `0 < P`.
2. Finite-window ratio separation for tail (`φ, φ_∞`) and margin-quenching (`ψ, ψ_∞`) profiles.
-/

namespace Paper.Library.LimitPurged.ForgetfulProjection

open scoped BigOperators

@[expose] public section
noncomputable section
set_option autoImplicit false

/-! ## Section 1: Symmetric / Skew Splitting & Truncated Tensor-2 Group -/

def outerProd {P : ℕ} (u v : Fin P → ℝ) (i j : Fin P) : ℝ := u i * v j
def symPart {P : ℕ} (C : Fin P → Fin P → ℝ) (i j : Fin P) : ℝ := (C i j + C j i) / 2
def skewPart {P : ℕ} (C : Fin P → Fin P → ℝ) (i j : Fin P) : ℝ := (C i j - C j i) / 2
def IsSym {P : ℕ} (C : Fin P → Fin P → ℝ) : Prop := ∀ i j : Fin P, C j i = C i j
def IsSkew {P : ℕ} (C : Fin P → Fin P → ℝ) : Prop := ∀ i j : Fin P, C j i = -C i j
def frobInner {P : ℕ} (A B : Fin P → Fin P → ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

lemma symPart_isSym {P : ℕ} (C : Fin P → Fin P → ℝ) : IsSym (symPart C) :=
  fun _ _ => by simp only [symPart]; ring
lemma skewPart_isSkew {P : ℕ} (C : Fin P → Fin P → ℝ) : IsSkew (skewPart C) :=
  fun _ _ => by simp only [skewPart]; ring
lemma symPart_add_skewPart {P : ℕ} (C : Fin P → Fin P → ℝ) : symPart C + skewPart C = C :=
  funext fun _ => funext fun _ => by simp only [Pi.add_apply, symPart, skewPart]; ring

/-- Frobenius orthogonality `⟨Sym, Skew⟩_F = 0`. -/
lemma frob_sym_skew_orth {P : ℕ} (A B : Fin P → Fin P → ℝ)
    (hA : IsSym A) (hB : IsSkew B) : ∑ i : Fin P, ∑ j : Fin P, A i j * B i j = 0 := by
  have hswap : ∑ i : Fin P, ∑ j : Fin P, A i j * B i j =
      -(∑ i : Fin P, ∑ j : Fin P, A i j * B i j) := by
    calc ∑ i : Fin P, ∑ j : Fin P, A i j * B i j
        = ∑ j : Fin P, ∑ i : Fin P, A i j * B i j := Finset.sum_comm
      _ = ∑ j : Fin P, ∑ i : Fin P, -(A j i * B j i) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
              rw [hA j i, hB j i]; ring
      _ = -(∑ j : Fin P, ∑ i : Fin P, A j i * B j i) := by simp only [Finset.sum_neg_distrib]
  linarith

/-- Uniqueness of the `Sym ⊕ Skew` decomposition `C = S + K`. -/
lemma sym_skew_unique {P : ℕ} (C S K : Fin P → Fin P → ℝ)
    (hsum : S + K = C) (hS : IsSym S) (hK : IsSkew K) : S = symPart C ∧ K = skewPart C := by
  have he : ∀ i j, S i j + K i j = C i j := fun i j => congrFun (congrFun hsum i) j
  refine ⟨funext fun i => funext fun j => ?_, funext fun i => funext fun j => ?_⟩
  · linarith [he i j, he j i, hS i j, hK i j, show symPart C i j = (C i j + C j i) / 2 from rfl]
  · linarith [he i j, he j i, hS i j, hK i j, show skewPart C i j = (C i j - C j i) / 2 from rfl]

/-- Truncated step-2 tensor (half-adder) state `(s, c)`. -/
@[ext]
structure TruncTensorTwo (P : ℕ) where
  s : Fin P → ℝ
  c : Fin P → Fin P → ℝ

instance instGroupTruncTensorTwo (P : ℕ) : Group (TruncTensorTwo P) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.s + y.s, x.c + y.c + outerProd x.s y.s⟩
  inv x := ⟨-x.s, -x.c + outerProd x.s x.s⟩
  mul_assoc x y z := TruncTensorTwo.ext
    (funext fun i => by change (x.s i + y.s i) + z.s i = x.s i + (y.s i + z.s i); ring)
    (funext fun i => funext fun j => by
      change (x.c i j + y.c i j + x.s i * y.s j) + z.c i j + (x.s i + y.s i) * z.s j =
        x.c i j + (y.c i j + z.c i j + y.s i * z.s j) + x.s i * (y.s j + z.s j); ring)
  one_mul x := TruncTensorTwo.ext
    (funext fun i => by change 0 + x.s i = x.s i; ring)
    (funext fun i => funext fun j => by change 0 + x.c i j + 0 * x.s j = x.c i j; ring)
  mul_one x := TruncTensorTwo.ext
    (funext fun i => by change x.s i + 0 = x.s i; ring)
    (funext fun i => funext fun j => by change x.c i j + 0 + x.s i * 0 = x.c i j; ring)
  inv_mul_cancel x := TruncTensorTwo.ext
    (funext fun i => by change -x.s i + x.s i = 0; ring)
    (funext fun i => funext fun j => by
      change (-x.c i j + x.s i * x.s j) + x.c i j + (-x.s i) * x.s j = 0; ring)

@[simp] lemma one_s {P : ℕ} : (1 : TruncTensorTwo P).s = 0 := rfl
@[simp] lemma one_c {P : ℕ} : (1 : TruncTensorTwo P).c = 0 := rfl
@[simp] lemma mul_s {P : ℕ} (x y : TruncTensorTwo P) : (x * y).s = x.s + y.s := rfl
@[simp] lemma mul_c {P : ℕ} (x y : TruncTensorTwo P) :
    (x * y).c = x.c + y.c + outerProd x.s y.s := rfl
@[simp] lemma inv_s {P : ℕ} (x : TruncTensorTwo P) : x⁻¹.s = -x.s := rfl
@[simp] lemma inv_c {P : ℕ} (x : TruncTensorTwo P) : x⁻¹.c = -x.c + outerProd x.s x.s := rfl

/-! ## Section 2: Forgetful Continuum Projection, Kernel & Commutator Subgroup -/

/-- Forgetful continuum projection `π_GF : (S, C) ↦ S`. -/
def forgetfulContinuumProj {P : ℕ} (x : TruncTensorTwo P) : Fin P → ℝ := x.s

lemma forgetfulContinuumProj_ker_central {P : ℕ}
    (a k : TruncTensorTwo P) (hk : forgetfulContinuumProj k = 0) :
    a * k = k * a ∧ a * k * a⁻¹ = k := by
  have hks : k.s = 0 := hk
  have hc : a * k = k * a := TruncTensorTwo.ext
    (funext fun _ => by simp only [mul_s, hks, Pi.add_apply, Pi.zero_apply]; ring)
    (funext fun _ => funext fun _ => by
      simp only [mul_c, hks, outerProd, Pi.add_apply, Pi.zero_apply]; ring)
  exact ⟨hc, by rw [hc, mul_assoc, mul_inv_cancel, mul_one]⟩

lemma commutator_eq_skew {P : ℕ} (x y : TruncTensorTwo P) :
    x * y * x⁻¹ * y⁻¹ = ⟨0, fun i j => 2 * skewPart (outerProd x.s y.s) i j⟩ :=
  TruncTensorTwo.ext
    (funext fun _ => by simp only [mul_s, inv_s, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]; ring)
    (funext fun _ => funext fun _ => by
      simp only [mul_c, mul_s, inv_c, inv_s, outerProd, skewPart, Pi.add_apply, Pi.neg_apply]; ring)

/-- Membership in the commutator subgroup `[T^(2), T^(2)]`. -/
inductive InCommSubgroup {P : ℕ} : TruncTensorTwo P → Prop
  | comm (x y : TruncTensorTwo P) : InCommSubgroup (x * y * x⁻¹ * y⁻¹)
  | one : InCommSubgroup 1
  | mul {a b : TruncTensorTwo P} : InCommSubgroup a → InCommSubgroup b → InCommSubgroup (a * b)
  | inv {a : TruncTensorTwo P} : InCommSubgroup a → InCommSubgroup a⁻¹

private def elemSkew {P : ℕ} (C : Fin P → Fin P → ℝ) (p : Fin P × Fin P) : TruncTensorTwo P :=
  let u : TruncTensorTwo P := ⟨fun i => if i = p.1 then C p.1 p.2 else 0, 0⟩
  let v : TruncTensorTwo P := ⟨fun i => if i = p.2 then 1 else 0, 0⟩
  u * v * u⁻¹ * v⁻¹

private lemma elemSkew_c {P : ℕ} (C : Fin P → Fin P → ℝ) (p : Fin P × Fin P) (a b : Fin P) :
    (elemSkew C p).c a b = (if a = p.1 ∧ b = p.2 then C p.1 p.2 else 0) -
      (if b = p.1 ∧ a = p.2 then C p.1 p.2 else 0) := by
  simp only [elemSkew, commutator_eq_skew, skewPart, outerProd]
  split_ifs <;> simp_all <;> ring

/-- Exact commutator subgroup characterization `[T^(2), T^(2)] = {0} × Skew`. -/
lemma inCommSubgroup_iff {P : ℕ} (z : TruncTensorTwo P) :
    InCommSubgroup z ↔ forgetfulContinuumProj z = 0 ∧ IsSkew z.c := by
  constructor
  · intro hz
    induction hz with
    | comm x y =>
      rw [commutator_eq_skew x y]
      exact ⟨rfl, fun i j => by dsimp only; linarith [skewPart_isSkew (outerProd x.s y.s) i j]⟩
    | one => exact ⟨rfl, fun _ _ => by simp only [one_c, Pi.zero_apply, neg_zero]⟩
    | @mul a b _ _ iha ihb =>
      have ha : a.s = 0 := iha.1
      have hb : b.s = 0 := ihb.1
      exact ⟨funext fun _ => by simp only [forgetfulContinuumProj, mul_s, ha, hb,
          Pi.add_apply, Pi.zero_apply, add_zero],
        fun i j => by simp only [mul_c, ha, hb, outerProd, Pi.add_apply, Pi.zero_apply,
          mul_zero, add_zero, iha.2 i j, ihb.2 i j]; ring⟩
    | @inv a _ iha =>
      have ha : a.s = 0 := iha.1
      exact ⟨funext fun _ => by simp only [forgetfulContinuumProj, inv_s, ha,
          Pi.neg_apply, Pi.zero_apply, neg_zero],
        fun i j => by simp only [inv_c, ha, outerProd, Pi.add_apply, Pi.neg_apply, Pi.zero_apply,
          mul_zero, add_zero, iha.2 i j]⟩
  · rintro ⟨hzs, hskew⟩
    let E : Fin P × Fin P → Fin P → Fin P → ℝ :=
      fun p a b => if p.1 < p.2 then (elemSkew z.c p).c a b else 0
    have hE : ∀ p, InCommSubgroup ⟨0, E p⟩ := fun p => by
      by_cases hp : p.1 < p.2
      · rw [show (⟨0, E p⟩ : TruncTensorTwo P) = elemSkew z.c p from
          TruncTensorTwo.ext (by simp only [elemSkew, commutator_eq_skew])
            (funext fun _ => funext fun _ => by simp only [E, hp, ite_true])]
        exact InCommSubgroup.comm _ _
      · rw [show (⟨0, E p⟩ : TruncTensorTwo P) = 1 from TruncTensorTwo.ext rfl
          (funext fun _ => funext fun _ => by simp only [E, hp, ite_false]; rfl)]
        exact InCommSubgroup.one
    have hprod : ∀ s : Finset (Fin P × Fin P),
        InCommSubgroup ⟨0, fun a b => ∑ p ∈ s, E p a b⟩ := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · have hemp : (⟨0, fun (a b : Fin P) =>
            ∑ p ∈ (∅ : Finset (Fin P × Fin P)), E p a b⟩ : TruncTensorTwo P) = 1 := by
          refine TruncTensorTwo.ext rfl ?_
          funext a b
          simp
        rw [hemp]
        exact InCommSubgroup.one
      · intro p s hp ih
        have hins : (⟨0, fun (a b : Fin P) => ∑ q ∈ insert p s, E q a b⟩ : TruncTensorTwo P) =
            ⟨0, E p⟩ * ⟨0, fun a b => ∑ q ∈ s, E q a b⟩ := by
          refine TruncTensorTwo.ext ?_ ?_
          · funext _
            simp only [mul_s, Pi.add_apply, Pi.zero_apply, add_zero]
          · funext a b
            simp only [mul_c, outerProd, Pi.add_apply, Pi.zero_apply,
              mul_zero, add_zero, Finset.sum_insert hp]
        rw [hins]
        exact InCommSubgroup.mul (hE p) ih
    have hlt : ∀ a b : Fin P, a < b → ∑ p : Fin P × Fin P, E p a b = z.c a b := fun a b hab => by
      rw [Finset.sum_eq_single (a, b)]
      · simp [E, hab, elemSkew_c, ne_of_gt hab]
      · intro p _ hne
        by_cases hp : p.1 < p.2
        · have h1 : ¬ (a = p.1 ∧ b = p.2) := fun h => hne (Prod.ext h.1.symm h.2.symm)
          have h2 : ¬ (b = p.1 ∧ a = p.2) := fun h =>
            lt_asymm hab (by rw [← h.1, ← h.2] at hp; exact hp)
          simp only [E, hp, ite_true, elemSkew_c, h1, h2, ite_false, sub_zero]
        · simp only [E, hp, ite_false]
      · exact fun h => (h (Finset.mem_univ _)).elim
    have hsum : ∀ a b : Fin P, ∑ p : Fin P × Fin P, E p a b = z.c a b := fun a b => by
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact hlt a b hab
      · rw [show z.c a a = 0 by linarith [hskew a a]]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hp : p.1 < p.2
        · have h1 : ¬ (a = p.1 ∧ a = p.2) := fun h => ne_of_lt hp (h.1.symm.trans h.2)
          simp only [E, hp, ite_true, elemSkew_c, h1, ite_false, sub_zero]
        · simp only [E, hp, ite_false]
      · calc ∑ p, E p a b = ∑ p, -E p b a := Finset.sum_congr rfl fun p _ => by
              by_cases hp : p.1 < p.2
              · simp only [E, hp, ite_true, elemSkew_c]; ring
              · simp only [E, hp, ite_false, neg_zero]
          _ = -∑ p, E p b a := by rw [Finset.sum_neg_distrib]
          _ = z.c a b := by rw [hlt b a hba]; linarith [hskew b a]
    rw [show z = ⟨0, fun a b => ∑ p : Fin P × Fin P, E p a b⟩ from
      TruncTensorTwo.ext hzs (funext fun a => funext fun b => (hsum a b).symm)]
    exact hprod Finset.univ

lemma sym_mem_ker_not_comm {P : ℕ} (hP : 0 < P) :
    ∃ k : TruncTensorTwo P,
      k ≠ 1 ∧ forgetfulContinuumProj k = 0 ∧ IsSym k.c ∧ ¬ InCommSubgroup k := by
  let k : TruncTensorTwo P := ⟨0, fun i j => if i = j then 1 else 0⟩
  refine ⟨k, fun h => ?_, rfl, fun _ _ => by dsimp only [k]; simp only [eq_comm], fun hc => ?_⟩
  · have hc := congrFun (congrFun (congrArg TruncTensorTwo.c h) ⟨0, hP⟩) ⟨0, hP⟩
    simp only [k, one_c, Pi.zero_apply, ite_true] at hc
    norm_num at hc
  · have hsk := ((inCommSubgroup_iff k).mp hc).2 ⟨0, hP⟩ ⟨0, hP⟩
    simp only [k, ite_true] at hsk
    norm_num at hsk

/-- Bundled half-adder homomorphism, Frobenius orthogonality, and strict commutator inclusion. -/
theorem half_adder_abelianization_homomorphism (P : ℕ) :
    (forgetfulContinuumProj (1 : TruncTensorTwo P) = 0 ∧
      (∀ x y : TruncTensorTwo P, forgetfulContinuumProj (x * y) =
        forgetfulContinuumProj x + forgetfulContinuumProj y) ∧
      (∀ x : TruncTensorTwo P, forgetfulContinuumProj x⁻¹ = -forgetfulContinuumProj x) ∧
      Function.Surjective (@forgetfulContinuumProj P)) ∧
    (∀ x : TruncTensorTwo P, forgetfulContinuumProj x = 0 ↔ x.s = 0) ∧
    (∀ a k : TruncTensorTwo P, forgetfulContinuumProj k = 0 →
      a * k = k * a ∧ a * k * a⁻¹ = k) ∧
    (∀ A B : Fin P → Fin P → ℝ, IsSym A → IsSkew B → frobInner A B = 0) ∧
    (∀ z : TruncTensorTwo P,
      InCommSubgroup z ↔ forgetfulContinuumProj z = 0 ∧ IsSkew z.c) ∧
    (∀ x : TruncTensorTwo P, forgetfulContinuumProj x = 0 →
      x = ⟨0, symPart x.c + skewPart x.c⟩ ∧ IsSym (symPart x.c) ∧ IsSkew (skewPart x.c) ∧
        ∀ S K : Fin P → Fin P → ℝ, IsSym S → IsSkew K → x = ⟨0, S + K⟩ →
          S = symPart x.c ∧ K = skewPart x.c) ∧
    (0 < P →
      (∃ k : TruncTensorTwo P,
        k ≠ 1 ∧ forgetfulContinuumProj k = 0 ∧ IsSym k.c ∧ ¬ InCommSubgroup k) ∧
      ¬ ∃ Φ : (Fin P → ℝ) → TruncTensorTwo P,
        ∀ x : TruncTensorTwo P, Φ (forgetfulContinuumProj x) = x) := by
  refine ⟨⟨rfl, fun _ _ => rfl, fun _ => rfl, fun v => ⟨⟨v, 0⟩, rfl⟩⟩, fun _ => Iff.rfl,
    forgetfulContinuumProj_ker_central, frob_sym_skew_orth, inCommSubgroup_iff,
    fun x hx => ⟨TruncTensorTwo.ext hx (symPart_add_skewPart x.c).symm, symPart_isSym x.c,
      skewPart_isSkew x.c, fun S K hS hK heq =>
        sym_skew_unique x.c S K (congrArg TruncTensorTwo.c heq).symm hS hK⟩,
    fun hP => ⟨sym_mem_ker_not_comm hP, ?_⟩⟩
  rintro ⟨Φ, hΦ⟩
  obtain ⟨k, hne, hk, _, _⟩ := sym_mem_ker_not_comm hP
  have h2 : Φ 0 = k := hk ▸ hΦ k
  exact hne (h2.symm.trans (hΦ 1))

/-! ## Section 3: Finite-Window Ratio & Margin-Quenching Separation -/

private lemma positive_floor_envelope (t_cut floor : ℝ) (hfloor : 0 < floor) :
    ∃ f : ℝ → ℝ, (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ → f t₂ ≤ f t₁) ∧ (∀ t : ℝ, floor ≤ f t) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ t : ℝ, f t ≤ ε) ∧ f t_cut ≤ floor ∧
      (∀ t : ℝ, t_cut ≤ t → f t ≤ floor) :=
  ⟨fun t => floor + max (t_cut - t) 0,
    fun t₁ t₂ hle => by
      linarith [max_le_max_right (0 : ℝ) (show t_cut - t₂ ≤ t_cut - t₁ by linarith)],
    fun t => by linarith [le_max_right (t_cut - t) 0],
    fun hall => Exists.elim (hall (floor / 2) (by linarith)) fun t ht => by
      linarith [le_max_right (t_cut - t) 0],
    by dsimp only; rw [sub_self, max_self, add_zero],
    fun t ht => by dsimp only; rw [max_eq_right (by linarith), add_zero]⟩

/-- Bundled tail and margin-quenching finite-window ratio separation theorem. -/
theorem finite_window_separation_non_sufficiency_and_non_necessity :
    (∀ Z_tail Z_max c κ_k : ℝ, 0 ≤ Z_tail → Z_tail ≤ Z_max → 0 < c → 0 < κ_k →
      ∃ φ₁ : ℝ → ℝ, (∀ R : ℝ, Z_tail ≤ R → 0 < φ₁ R) ∧
        (∀ R₁ R₂ : ℝ, Z_tail ≤ R₁ → R₁ ≤ R₂ → φ₁ R₂ ≤ φ₁ R₁) ∧
        (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, Z_tail ≤ R ∧ φ₁ R ≤ ε) ∧
        c * κ_k < φ₁ Z_max ∧ (∀ R : ℝ, Z_tail ≤ R → R ≤ Z_max → c * κ_k < φ₁ R)) ∧
    (∀ Z_tail Z_cut c κ_k : ℝ, 0 ≤ Z_tail → Z_tail ≤ Z_cut → 0 < c → 0 < κ_k →
      ∃ (φ₂ : ℝ → ℝ) (ε_inf : ℝ), 0 < ε_inf ∧
        (∀ R₁ R₂ : ℝ, R₁ ≤ R₂ → φ₂ R₂ ≤ φ₂ R₁) ∧ (∀ R : ℝ, ε_inf ≤ φ₂ R) ∧
        ¬ (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, Z_tail ≤ R ∧ φ₂ R ≤ ε) ∧
        φ₂ Z_cut ≤ c * κ_k ∧ (∀ R : ℝ, Z_cut ≤ R → φ₂ R ≤ c * κ_k)) ∧
    (∀ M_max c : ℝ, 0 < c →
      ∃ ψ : ℝ → ℝ, (∀ m : ℝ, 0 < ψ m) ∧
        (∀ m₁ m₂ : ℝ, m₁ ≤ m₂ → ψ m₂ ≤ ψ m₁) ∧
        (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ψ M ≤ ε) ∧
        c < ψ M_max ∧ (∀ m : ℝ, m ≤ M_max → c < ψ m)) ∧
    (∀ M_cap c : ℝ, 0 < c →
      ∃ (ψ_inf : ℝ → ℝ) (floor : ℝ), 0 < floor ∧
        (∀ m₁ m₂ : ℝ, m₁ ≤ m₂ → ψ_inf m₂ ≤ ψ_inf m₁) ∧ (∀ m : ℝ, floor ≤ ψ_inf m) ∧
        ¬ (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ψ_inf M ≤ ε) ∧
        ψ_inf M_cap ≤ c ∧ (∀ m : ℝ, M_cap ≤ m → ψ_inf m ≤ c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Z_tail Z_max c κ_k _ hZm hc hκ
    let A : ℝ := 2 * c * κ_k * (Z_max - Z_tail + 1)
    have hA : 0 < A := mul_pos (mul_pos (mul_pos (by norm_num) hc) hκ) (by linarith)
    have hval : A / (Z_max - Z_tail + 1) = 2 * c * κ_k := by
      dsimp only [A]; rw [mul_div_assoc, div_self (by linarith), mul_one]
    exact ⟨fun R => A / (R - Z_tail + 1), fun R hR => div_pos hA (by linarith),
      fun R₁ R₂ hR₁ hle => div_le_div_of_nonneg_left hA.le (by linarith) (by linarith),
      fun ε hε => ⟨Z_tail + A / ε, by linarith [div_nonneg hA.le hε.le], by
        dsimp only
        rw [div_le_iff₀ (by linarith [div_pos hA hε])]
        linarith [div_mul_cancel₀ A hε.ne',
          show ε * ((Z_tail + A / ε) - Z_tail + 1) = ε + A / ε * ε by ring]⟩,
      by dsimp only; linarith [mul_pos hc hκ, hval],
      fun R hR hRZ => by
        dsimp only
        have hle : A / (Z_max - Z_tail + 1) ≤ A / (R - Z_tail + 1) :=
          div_le_div_of_nonneg_left hA.le (by linarith) (by linarith)
        linarith [mul_pos hc hκ, hval, hle]⟩
  · intro Z_tail Z_cut c κ_k _ _ hc hκ
    obtain ⟨φ₂, hanti, hlb, hnot, hcut, hall⟩ := positive_floor_envelope Z_cut (c * κ_k) (mul_pos hc hκ)
    exact ⟨φ₂, c * κ_k, mul_pos hc hκ, hanti, hlb,
      fun h => hnot fun ε hε => Exists.elim (h ε hε) fun R hR => ⟨R, hR.2⟩, hcut, hall⟩
  · intro M_max c hc
    refine ⟨fun m => 2 * c / (1 + max 0 (m - M_max)),
      fun m => div_pos (by linarith) (by linarith [le_max_left (0 : ℝ) (m - M_max)]),
      fun m₁ m₂ hle => div_le_div_of_nonneg_left (by linarith)
        (by linarith [le_max_left (0 : ℝ) (m₁ - M_max)])
        (by linarith [max_le_max_left (0 : ℝ) (show m₁ - M_max ≤ m₂ - M_max by linarith)]),
      fun ε hε => ⟨M_max + 2 * c / ε, by
        dsimp only
        have hq : 0 < 2 * c / ε := div_pos (by linarith) hε
        rw [show (M_max + 2 * c / ε) - M_max = 2 * c / ε by ring,
          max_eq_right hq.le, div_le_iff₀ (by linarith)]
        linarith [div_mul_cancel₀ (2 * c) hε.ne',
          show ε * (1 + 2 * c / ε) = ε + 2 * c / ε * ε by ring]⟩,
      by dsimp only; rw [sub_self, max_self, add_zero, div_one]; linarith,
      fun m hm => by dsimp only; rw [max_eq_left (by linarith), add_zero, div_one]; linarith⟩
  · intro M_cap c hc
    obtain ⟨ψ_inf, hanti, hlb, hnot, hcap, hall⟩ := positive_floor_envelope M_cap c hc
    exact ⟨ψ_inf, c, hc, hanti, hlb, hnot, hcap, hall⟩

end
end
end Paper.Library.LimitPurged.ForgetfulProjection
