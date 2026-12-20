module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

/-!
# SpacetimeClosure.Core: CE Residual Floor & Powerset-Card Variance Identities
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.Core.MiniBatchLaplacianVariance
set_option autoImplicit false
open scoped BigOperators
noncomputable section
/-! ## Section 2 — Theorem M2: Mini-Batch Variance Floor, Data-Laplacian Split, & Holonomy -/

/-- Exact limit-purged Softmax Cross-Entropy residual squared-norm floor `(C / (C - 1)) (1 - p_y)² ≤ ‖r‖₂²`. -/
theorem ce_residual_norm_sq_lower_bound {C : ℕ} (hC : 2 ≤ C) (p : Fin C → ℝ) (y : Fin C)
    (hp_sum : ∑ c : Fin C, p c = 1) :
    ((C : ℝ) / ((C : ℝ) - 1)) * (1 - p y) ^ 2 ≤
      ∑ c : Fin C, (p c - if c = y then (1 : ℝ) else 0) ^ 2 := by
  let S : Finset (Fin C) := Finset.univ.erase y
  have herase : ∑ c ∈ S, p c = 1 - p y := by
    linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ y)]
  have hdecomp : ∑ c : Fin C, (p c - if c = y then (1 : ℝ) else 0) ^ 2 =
      (1 - p y) ^ 2 + ∑ c ∈ S, (p c) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun c => (p c - if c = y then (1 : ℝ) else 0) ^ 2)
      (Finset.mem_univ y)]
    have hy : (p y - if y = y then (1 : ℝ) else 0) ^ 2 = (1 - p y) ^ 2 := by
      simp
      ring
    have hrest : ∑ c ∈ S, (p c - if c = y then (1 : ℝ) else 0) ^ 2 = ∑ c ∈ S, (p c) ^ 2 :=
      Finset.sum_congr rfl fun c hc => by
        have hne : c ≠ y := (Finset.mem_erase.mp hc).1
        simp [hne]
    rw [hy, hrest]
  have hcard : (S.card : ℝ) = (C : ℝ) - 1 := by
    have hSc : S.card = C - 1 := by simp [S, Finset.card_erase_of_mem]
    rw [hSc, Nat.cast_sub (by omega), Nat.cast_one]
  have hCm1_pos : (0 : ℝ) < (C : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S p (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  rw [herase, hcard] at hcs
  have hS_lb : (1 - p y) ^ 2 / ((C : ℝ) - 1) ≤ ∑ c ∈ S, (p c) ^ 2 :=
    (div_le_iff₀ hCm1_pos).mpr hcs
  rw [hdecomp]
  have hcoeff : ((C : ℝ) / ((C : ℝ) - 1)) * (1 - p y) ^ 2 =
      (1 - p y) ^ 2 + (1 - p y) ^ 2 / ((C : ℝ) - 1) := by
    field_simp [hCm1_pos.ne']
    ring
  linarith

private lemma card_powersetCard_superset_map {N B : ℕ} (σ : Fin N ≃ Fin N) (T : Finset (Fin N)) :
    (((Finset.univ : Finset (Fin N)).powersetCard B).filter (fun s => T ⊆ s)).card =
      (((Finset.univ : Finset (Fin N)).powersetCard B).filter
        (fun s => T.map σ.toEmbedding ⊆ s)).card := by
  refine Finset.card_bij (fun s _ => s.map σ.toEmbedding) ?_ ?_ ?_
  · intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsB, hTs⟩
    have hcard : s.card = B := (Finset.mem_powersetCard.mp hsB).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.map_subset_map.mpr hTs⟩
    rw [Finset.card_map, hcard]
  · intro s₁ _ s₂ _ hEq
    ext x
    have hx := Finset.ext_iff.mp hEq (σ x)
    simpa using hx
  · intro s' hs'
    rcases Finset.mem_filter.mp hs' with ⟨hs'B, hTs'⟩
    have hcard : s'.card = B := (Finset.mem_powersetCard.mp hs'B).2
    refine ⟨s'.map σ.symm.toEmbedding, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
    · rw [Finset.card_map, hcard]
    · intro x hx
      have hσx : σ x ∈ s' := hTs' (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      exact Finset.mem_map.mpr ⟨σ x, hσx, by simp⟩
    · ext x
      simp

lemma powersetCard_pos {N B : ℕ} (hB_le : B ≤ N) :
    0 < ((Finset.univ : Finset (Fin N)).powersetCard B).card := by
  have hcard : B ≤ (Finset.univ : Finset (Fin N)).card := by simpa using hB_le
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
  exact Finset.card_pos.mpr ⟨s, Finset.mem_powersetCard.mpr ⟨hs_sub, hs_card⟩⟩

private lemma sum_pair_erase {N : ℕ} {M : Type*} [AddCommMonoid M] (s : Finset (Fin N))
    (f : Fin N → Fin N → M) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, if i ∈ s ∧ j ∈ s then f i j else 0 := by
  have hs : s = Finset.univ.filter (fun i => i ∈ s) := by
    ext i
    simp
  have hinner : ∀ i : Fin N, (∑ j ∈ s.erase i, f i j) =
      ∑ j ∈ Finset.univ.erase i, if j ∈ s then f i j else 0 := fun i => by
    have hse : s.erase i = (Finset.univ.erase i).filter (fun j => j ∈ s) := by
      ext j
      simp [Finset.mem_erase, and_comm]
    rw [hse, Finset.sum_filter]
  calc (∑ i ∈ s, ∑ j ∈ s.erase i, f i j)
      = ∑ i ∈ Finset.univ.filter (fun i => i ∈ s),
          ∑ j ∈ Finset.univ.erase i, if j ∈ s then f i j else 0 := by
          rw [← hs]
          exact Finset.sum_congr rfl fun i _ => hinner i
    _ = ∑ i : Fin N, if i ∈ s then
          (∑ j ∈ Finset.univ.erase i, if j ∈ s then f i j else 0) else 0 := by
          rw [Finset.sum_filter]
    _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, if i ∈ s ∧ j ∈ s then f i j else 0 :=
          Finset.sum_congr rfl fun i _ => by
            by_cases hi : i ∈ s
            · simp [hi]
            · simp [hi]

private lemma powersetCard_sum_singleton {N B : ℕ} (i₀ : Fin N) (w : Fin N → ℝ) :
    let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
    let c₁ := (F_B.filter (fun s => i₀ ∈ s)).card
    N * c₁ = F_B.card * B ∧
      ∑ s ∈ F_B, ∑ i ∈ s, w i = (c₁ : ℝ) * ∑ i : Fin N, w i := by
  intro F_B c₁
  have hc₁_eq : ∀ i : Fin N, (F_B.filter (fun s => i ∈ s)).card = c₁ := fun i => by
    have hmap : ({i₀} : Finset (Fin N)).map (Equiv.swap i₀ i).toEmbedding = {i} := by
      ext x
      simp [Equiv.swap_apply_left]
    have hbij := card_powersetCard_superset_map (B := B) (Equiv.swap i₀ i) {i₀}
    rw [hmap] at hbij
    simpa [c₁, Finset.singleton_subset_iff] using hbij.symm
  refine ⟨?_, ?_⟩
  · have hL : (∑ s ∈ F_B, ∑ _i ∈ s, (1 : ℕ)) = F_B.card * B := by
      calc (∑ s ∈ F_B, ∑ _i ∈ s, (1 : ℕ))
          = ∑ s ∈ F_B, s.card := Finset.sum_congr rfl fun _ _ => by simp
        _ = ∑ _s ∈ F_B, B := Finset.sum_congr rfl fun _ hs => (Finset.mem_powersetCard.mp hs).2
        _ = F_B.card * B := by simp
    have hR : (∑ s ∈ F_B, ∑ _i ∈ s, (1 : ℕ)) = N * c₁ := by
      calc (∑ s ∈ F_B, ∑ _i ∈ s, (1 : ℕ))
          = ∑ i : Fin N, ∑ s ∈ F_B, if i ∈ s then (1 : ℕ) else 0 := by
              rw [← Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => by simp
        _ = ∑ _i : Fin N, c₁ := Finset.sum_congr rfl fun i _ => by simp [hc₁_eq i]
        _ = N * c₁ := by simp
    omega
  · calc ∑ s ∈ F_B, ∑ i ∈ s, w i
        = ∑ i : Fin N, ∑ s ∈ F_B, if i ∈ s then w i else 0 := by
            rw [← Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => by simp
      _ = ∑ i : Fin N, (c₁ : ℝ) * w i := Finset.sum_congr rfl fun i _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc₁_eq i]
      _ = (c₁ : ℝ) * ∑ i : Fin N, w i := by rw [← Finset.mul_sum]

lemma powersetCard_linear_avg {N B : ℕ} (hN : 1 ≤ N) (hB_pos : 1 ≤ B) (hB_le : B ≤ N)
    (u : Fin N → ℝ) :
    let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
    (1 / (F_B.card : ℝ)) * ∑ s ∈ F_B, ((1 / (B : ℝ)) * ∑ i ∈ s, u i) =
      (1 / (N : ℝ)) * ∑ i : Fin N, u i := by
  intro F_B
  let i₀ : Fin N := ⟨0, hN⟩
  let c₁ : ℕ := (F_B.filter (fun s => i₀ ∈ s)).card
  have ⟨hcount, hsum⟩ :
      N * c₁ = F_B.card * B ∧
        ∑ s ∈ F_B, ∑ i ∈ s, u i = (c₁ : ℝ) * ∑ i : Fin N, u i :=
    powersetCard_sum_singleton (B := B) i₀ u
  have hF_pos : (0 : ℝ) < (F_B.card : ℝ) := by exact_mod_cast powersetCard_pos hB_le
  have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hcountR : (N : ℝ) * (c₁ : ℝ) = (F_B.card : ℝ) * (B : ℝ) := by exact_mod_cast hcount
  have hc₁_val : (c₁ : ℝ) = (F_B.card : ℝ) * (B : ℝ) / (N : ℝ) := by
    rw [eq_div_iff hN_posR.ne']
    linarith [hcountR]
  rw [← Finset.mul_sum, hsum, hc₁_val]
  field_simp [hF_pos.ne', hB_posR.ne', hN_posR.ne']

lemma powersetCard_centered_sq_avg {N B : ℕ} (hN : 2 ≤ N) (hB_pos : 1 ≤ B) (hB_lt : B < N)
    (u : Fin N → ℝ) (hu : ∑ i : Fin N, u i = 0) :
    let F_B := (Finset.univ : Finset (Fin N)).powersetCard B
    (1 / (F_B.card : ℝ)) * ∑ s ∈ F_B, ((1 / (B : ℝ)) * ∑ i ∈ s, u i) ^ 2 =
      (((N : ℝ) - (B : ℝ)) / ((B : ℝ) * ((N : ℝ) - 1))) *
        ((1 / (N : ℝ)) * ∑ i : Fin N, (u i) ^ 2) := by
  intro F_B
  let i₀ : Fin N := ⟨0, by omega⟩
  let j₀ : Fin N := ⟨1, by omega⟩
  let c₁ : ℕ := (F_B.filter (fun s => i₀ ∈ s)).card
  let c₂ : ℕ := (F_B.filter (fun s => i₀ ∈ s ∧ j₀ ∈ s)).card
  have ⟨hcount1, hdiag⟩ :
      N * c₁ = F_B.card * B ∧
        ∑ s ∈ F_B, ∑ i ∈ s, (u i) ^ 2 = (c₁ : ℝ) * ∑ i : Fin N, (u i) ^ 2 :=
    powersetCard_sum_singleton (B := B) i₀ (fun i => (u i) ^ 2)
  have hc₂_eq : ∀ i : Fin N, ∀ j ∈ Finset.univ.erase i,
      (F_B.filter (fun s => i ∈ s ∧ j ∈ s)).card = c₂ := by
    intro i j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hij₀ : j₀ ≠ i₀ := fun h => by simpa [i₀, j₀] using congrArg Fin.val h
    let σ₁ : Fin N ≃ Fin N := Equiv.swap i₀ i
    let σ₂ : Fin N ≃ Fin N := Equiv.swap (σ₁ j₀) j
    let σ : Fin N ≃ Fin N := σ₁.trans σ₂
    have hσi : σ i₀ = i := by
      have hi_ne1 : i ≠ σ₁ j₀ := by
        have : σ₁ i₀ = i := Equiv.swap_apply_left i₀ i
        intro hEq
        exact hij₀ (σ₁.injective (this.trans hEq).symm)
      change σ₂ (σ₁ i₀) = i
      rw [Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hi_ne1 hji.symm
    have hσj : σ j₀ = j := by
      change σ₂ (σ₁ j₀) = j
      exact Equiv.swap_apply_left (σ₁ j₀) j
    have hmap : ({i₀, j₀} : Finset (Fin N)).map σ.toEmbedding = {i, j} := by
      ext x
      simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, rfl | rfl, rfl⟩
        · exact Or.inl hσi
        · exact Or.inr hσj
      · rintro (rfl | rfl)
        · exact ⟨i₀, Or.inl rfl, hσi⟩
        · exact ⟨j₀, Or.inr rfl, hσj⟩
    have hbij := card_powersetCard_superset_map (B := B) σ {i₀, j₀}
    rw [hmap] at hbij
    simpa [c₂, Finset.insert_subset_iff, Finset.singleton_subset_iff] using hbij.symm
  have hcount2 : N * ((N - 1) * c₂) = F_B.card * (B * (B - 1)) := by
    have hL : (∑ s ∈ F_B, ∑ i ∈ s, ∑ _j ∈ s.erase i, (1 : ℕ)) = F_B.card * (B * (B - 1)) := by
      calc (∑ s ∈ F_B, ∑ i ∈ s, ∑ _j ∈ s.erase i, (1 : ℕ))
          = ∑ s ∈ F_B, ∑ _i ∈ s, (B - 1) := Finset.sum_congr rfl fun s hs =>
              Finset.sum_congr rfl fun i hi => by
                simp [Finset.card_erase_of_mem hi, (Finset.mem_powersetCard.mp hs).2]
        _ = ∑ _s ∈ F_B, B * (B - 1) := Finset.sum_congr rfl fun s hs => by
              simp [(Finset.mem_powersetCard.mp hs).2]
        _ = F_B.card * (B * (B - 1)) := by simp
    have hR : (∑ s ∈ F_B, ∑ i ∈ s, ∑ _j ∈ s.erase i, (1 : ℕ)) = N * ((N - 1) * c₂) := by
      calc (∑ s ∈ F_B, ∑ i ∈ s, ∑ _j ∈ s.erase i, (1 : ℕ))
          = ∑ s ∈ F_B, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              if i ∈ s ∧ j ∈ s then (1 : ℕ) else 0 :=
              Finset.sum_congr rfl fun s _ => sum_pair_erase s (fun _ _ => (1 : ℕ))
        _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              ∑ s ∈ F_B, if i ∈ s ∧ j ∈ s then (1 : ℕ) else 0 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin N, ∑ _j ∈ Finset.univ.erase i, c₂ :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
                simp [hc₂_eq i j hj]
        _ = N * ((N - 1) * c₂) := by simp [Finset.card_erase_of_mem]
    omega
  have hsum_sq : ∑ s ∈ F_B, (∑ i ∈ s, u i) ^ 2 =
      ((c₁ : ℝ) - (c₂ : ℝ)) * ∑ i : Fin N, (u i) ^ 2 := by
    have hsplit : ∀ t : Finset (Fin N), (∑ i ∈ t, u i) ^ 2 =
        (∑ i ∈ t, (u i) ^ 2) + ∑ i ∈ t, ∑ j ∈ t.erase i, u i * u j := fun t => by
      rw [sq, Finset.sum_mul]
      calc ∑ i ∈ t, u i * ∑ j ∈ t, u j
          = ∑ i ∈ t, ((u i) ^ 2 + ∑ j ∈ t.erase i, u i * u j) :=
              Finset.sum_congr rfl fun i hi => by
                rw [← Finset.add_sum_erase t u hi, mul_add, sq, Finset.mul_sum]
        _ = (∑ i ∈ t, (u i) ^ 2) + ∑ i ∈ t, ∑ j ∈ t.erase i, u i * u j := Finset.sum_add_distrib
    have hoff_univ : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, u i * u j =
        -∑ i : Fin N, (u i) ^ 2 := by
      have h0 := hsplit Finset.univ
      rw [hu] at h0
      linarith
    have hoff : ∑ s ∈ F_B, ∑ i ∈ s, ∑ j ∈ s.erase i, u i * u j =
        (c₂ : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, u i * u j := by
      calc ∑ s ∈ F_B, ∑ i ∈ s, ∑ j ∈ s.erase i, u i * u j
          = ∑ s ∈ F_B, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              if i ∈ s ∧ j ∈ s then u i * u j else 0 :=
              Finset.sum_congr rfl fun s _ => sum_pair_erase s (fun i j => u i * u j)
        _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
              ∑ s ∈ F_B, if i ∈ s ∧ j ∈ s then u i * u j else 0 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (c₂ : ℝ) * (u i * u j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc₂_eq i j hj]
        _ = (c₂ : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, u i * u j := by
              simp_rw [← Finset.mul_sum]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, hdiag, hoff, hoff_univ]
    ring
  have hF_pos : (0 : ℝ) < (F_B.card : ℝ) := by exact_mod_cast powersetCard_pos hB_lt.le
  have hB_posR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_posR : (0 : ℝ) < (N : ℝ) := by linarith
  have hNm1_posR : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hc1R : (N : ℝ) * (c₁ : ℝ) = (F_B.card : ℝ) * (B : ℝ) := by exact_mod_cast hcount1
  have hc2R : (N : ℝ) * (((N : ℝ) - 1) * (c₂ : ℝ)) =
      (F_B.card : ℝ) * ((B : ℝ) * ((B : ℝ) - 1)) := by
    have hcast : ((N * ((N - 1) * c₂) : ℕ) : ℝ) = ((F_B.card * (B * (B - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hcount2
    simpa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub hB_pos] using hcast
  have hpull : ∑ s ∈ F_B, ((1 / (B : ℝ)) * ∑ i ∈ s, u i) ^ 2 =
      (1 / (B : ℝ) ^ 2) * ∑ s ∈ F_B, (∑ i ∈ s, u i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hdiff_val : (c₁ : ℝ) - (c₂ : ℝ) =
      (F_B.card : ℝ) * (B : ℝ) * ((N : ℝ) - (B : ℝ)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
    rw [eq_div_iff (mul_pos hN_posR hNm1_posR).ne']
    nlinarith [hc1R, hc2R]
  rw [hpull, hsum_sq, hdiff_val]
  field_simp [hF_pos.ne', hB_posR.ne', hN_posR.ne', hNm1_posR.ne']

end

end Paper.Library.CoherentFitting.SpacetimeClosure.Core.MiniBatchLaplacianVariance
