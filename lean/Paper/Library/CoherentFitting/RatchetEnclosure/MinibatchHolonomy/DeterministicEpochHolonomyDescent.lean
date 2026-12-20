module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.GaussNewtonHarmonicDecay
public import Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
public import Mathlib.Tactic

/-!
# `DeterministicEpochHolonomyDescent`

Deterministic without-replacement epoch-partition macro-step descent and order-dependent
discrete holonomy (Discrete Lévy Area) commutator bounds — zero probability, zero martingales,
zero `δ_mb`, zero `ε_goal`-dependent step sizes, and zero Grönwall exponentials.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge

open Matrix
open scoped BigOperators Matrix
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_zero vecNorm_smul
   dotProduct_le_vecNorm_mul vecNorm_sub_le vecNorm_sum_le)
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss (BregmanMarginLoss)

noncomputable section
set_option autoImplicit false

/-! ### Section 1: Exact Deterministic Without-Replacement Epoch Partition Identity -/

/-- Without-replacement partition of `Fin N` into `K` disjoint mini-batches of size `B_sz`. -/
structure EpochPartition (N K B_sz : ℕ) where
  batches : Fin K → Finset (Fin N)
  hK : 1 ≤ K
  hB : 1 ≤ B_sz
  disjoint : Pairwise fun a b => Disjoint (batches a) (batches b)
  cover : Finset.biUnion Finset.univ batches = Finset.univ
  card_eq : ∀ j : Fin K, (batches j).card = B_sz

lemma EpochPartition.card_mul_eq {N K B_sz : ℕ} (P : EpochPartition N K B_sz) : K * B_sz = N := by
  have hcard : (Finset.univ.biUnion P.batches).card = ∑ j : Fin K, (P.batches j).card :=
    Finset.card_biUnion fun _ _ _ _ hab => P.disjoint hab
  rw [P.cover, Finset.card_univ, Fintype.card_fin] at hcard
  simpa [P.card_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hcard.symm

/-- Mini-batch mean gradient on batch `j : Fin K` of an epoch partition `P`. -/
def batchGrad {N K B_sz p : ℕ} (P : EpochPartition N K B_sz)
    (g_samp : Fin N → (Fin p → ℝ)) (j : Fin K) : Fin p → ℝ :=
  (1 / (B_sz : ℝ)) • ∑ i ∈ P.batches j, g_samp i

/-- Full empirical mean gradient over `Fin N`. -/
def fullGrad {N p : ℕ} (g_samp : Fin N → (Fin p → ℝ)) : Fin p → ℝ := (1 / (N : ℝ)) • ∑ i : Fin N, g_samp i

/-- **Exact Deterministic Without-Replacement Epoch Partition Identity**:
`∑ j : Fin K, batchGrad P g_samp j = (K : ℝ) • fullGrad g_samp`. -/
theorem epoch_partition_sum_eq_full_grad {N K B_sz p : ℕ}
    (P : EpochPartition N K B_sz) (g_samp : Fin N → (Fin p → ℝ)) :
    (∑ j : Fin K, batchGrad P g_samp j) = (K : ℝ) • fullGrad g_samp := by
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hK; omega : K ≠ 0)
  have hB_ne : (B_sz : ℝ) ≠ 0 := by exact_mod_cast (by have := P.hB; omega : B_sz ≠ 0)
  have hN_eq : (N : ℝ) = (K : ℝ) * (B_sz : ℝ) := by exact_mod_cast P.card_mul_eq.symm
  have hsum : (∑ j : Fin K, ∑ i ∈ P.batches j, g_samp i) = ∑ i : Fin N, g_samp i := by
    rw [← Finset.sum_biUnion (fun _ _ _ _ hab => P.disjoint hab), P.cover]
  rw [fullGrad, smul_smul]; simp only [batchGrad, ← Finset.smul_sum, hsum]
  congr 1; rw [hN_eq]; field_simp [hK_ne, hB_ne]

/-! ### Section 2: Exact 1-Epoch Macro-Step & Discrete Lévy Area Commutator -/

/-- Deterministic 1-epoch sequential without-replacement SGD trajectory along `0, ..., K - 1`. -/
def epochInnerTraj {K p : ℕ} (g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ))
    (η : ℝ) (θ_0 : Fin p → ℝ) : ℕ → (Fin p → ℝ)
  | 0 => θ_0
  | j + 1 => if h : j < K then
      epochInnerTraj g_batch η θ_0 j - η • g_batch ⟨j, h⟩ (epochInnerTraj g_batch η θ_0 j)
    else epochInnerTraj g_batch η θ_0 j

/-- Single-epoch macro-step map `θ ↦ epochInnerTraj g_batch η θ K`. -/
def epochStep {K p : ℕ} (g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ))
    (η : ℝ) (θ_0 : Fin p → ℝ) : Fin p → ℝ := epochInnerTraj g_batch η θ_0 K

/-- Multi-epoch deterministic trajectory `θ_epoch (e + 1) = epochStep g_batch η (θ_epoch e)`. -/
def epochTraj {K p : ℕ} (g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ))
    (η : ℝ) (θ_0 : Fin p → ℝ) : ℕ → (Fin p → ℝ)
  | 0 => θ_0
  | e + 1 => epochStep g_batch η (epochTraj g_batch η θ_0 e)

/-- Order-dependent epoch commutator / holonomy defect `∑ j, (g_batch j (θ_inner j) - g_batch j θ_0)`. -/
def epochHolonomyDefect {K p : ℕ} (g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ))
    (η : ℝ) (θ_0 : Fin p → ℝ) : Fin p → ℝ :=
  ∑ j : Fin K, (g_batch j (epochInnerTraj g_batch η θ_0 j.val) - g_batch j θ_0)

private lemma epochInnerTraj_sub_init {K p : ℕ}
    (g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ)) (η : ℝ) (θ_0 : Fin p → ℝ) :
    ∀ n : ℕ, epochInnerTraj g_batch η θ_0 n - θ_0 =
      -η • ∑ j ∈ Finset.range n, if h : j < K then g_batch ⟨j, h⟩ (epochInnerTraj g_batch η θ_0 j) else 0
  | 0 => by simp [epochInnerTraj]
  | n + 1 => by
      have ih := epochInnerTraj_sub_init g_batch η θ_0 n
      rw [Finset.sum_range_succ, smul_add]; dsimp only [epochInnerTraj]
      split_ifs with h
      · ext i; have hih := congr_fun ih i
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hih ⊢; linarith
      · simp [ih]

/-- **Exact 1-Epoch Macro-Step Decomposition (`epoch_macro_step_commutator_identity`)**:
`epochStep g_batch η θ_0 - θ_0 = -((K : ℝ) * η) • g_full θ_0 - η • E_hol`. -/
theorem epoch_macro_step_commutator_identity {N K B_sz p : ℕ}
    (P : EpochPartition N K B_sz) (g_samp : Fin N → (Fin p → ℝ) → (Fin p → ℝ))
    (η : ℝ) (θ_0 : Fin p → ℝ) :
    let g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ) := fun j θ => batchGrad P (fun i => g_samp i θ) j
    let g_full : (Fin p → ℝ) → (Fin p → ℝ) := fun θ => fullGrad (fun i => g_samp i θ)
    epochStep g_batch η θ_0 - θ_0 = -((K : ℝ) * η) • g_full θ_0 - η • epochHolonomyDefect g_batch η θ_0 := by
  intro g_batch g_full
  have hfin : (∑ j ∈ Finset.range K,
      if h : j < K then g_batch ⟨j, h⟩ (epochInnerTraj g_batch η θ_0 j) else 0) =
      ∑ j : Fin K, g_batch j (epochInnerTraj g_batch η θ_0 j.val) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j =>
      if h : j < K then g_batch ⟨j, h⟩ (epochInnerTraj g_batch η θ_0 j) else 0)]
    exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  have hsplit : (∑ j : Fin K, g_batch j (epochInnerTraj g_batch η θ_0 j.val)) =
      (∑ j : Fin K, g_batch j θ_0) + epochHolonomyDefect g_batch η θ_0 := by
    rw [epochHolonomyDefect, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => (add_sub_cancel _ _).symm
  rw [epochStep, epochInnerTraj_sub_init, hfin, hsplit,
    epoch_partition_sum_eq_full_grad P (fun i => g_samp i θ_0), smul_add, smul_smul]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Exact `K = 2` Discrete Commutator / Discrete Lévy Area (`two_batch_discrete_levy_commutator`)**:
For affine gradients `g_0(θ) = A_0 θ + b_0`, `g_1(θ) = A_1 θ + b_1`, reversing epoch order
`(B_1, B_0)` vs `(B_0, B_1)` differs by exactly `η² • (A_1 *ᵥ g_0(θ_0) - A_0 *ᵥ g_1(θ_0))`. -/
theorem two_batch_discrete_levy_commutator {p : ℕ}
    (A_0 A_1 : Matrix (Fin p) (Fin p) ℝ) (b_0 b_1 θ_0 : Fin p → ℝ) (η : ℝ) :
    let g_0 : (Fin p → ℝ) → (Fin p → ℝ) := fun θ => A_0 *ᵥ θ + b_0
    let g_1 : (Fin p → ℝ) → (Fin p → ℝ) := fun θ => A_1 *ᵥ θ + b_1
    let g_fwd : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ) := fun j θ => if j = 0 then g_0 θ else g_1 θ
    let g_rev : Fin 2 → (Fin p → ℝ) → (Fin p → ℝ) := fun j θ => if j = 0 then g_1 θ else g_0 θ
    epochStep g_fwd η θ_0 - θ_0 = -η • (g_0 θ_0 + g_1 θ_0) + (η ^ 2) • (A_1 *ᵥ g_0 θ_0) ∧
    epochHolonomyDefect g_fwd η θ_0 = -η • (A_1 *ᵥ g_0 θ_0) ∧
    epochStep g_fwd η θ_0 - epochStep g_rev η θ_0 = (η ^ 2) • (A_1 *ᵥ g_0 θ_0 - A_0 *ᵥ g_1 θ_0) ∧
    (b_0 = 0 → b_1 = 0 →
      epochStep g_fwd η θ_0 - epochStep g_rev η θ_0 = (η ^ 2) • ((A_1 * A_0 - A_0 * A_1) *ᵥ θ_0)) := by
  intro g_0 g_1 g_fwd g_rev
  have hgen : ∀ (M_0 M_1 : Matrix (Fin p) (Fin p) ℝ) (c_0 c_1 : Fin p → ℝ),
      epochStep (fun (j : Fin 2) θ => if j = 0 then M_0 *ᵥ θ + c_0 else M_1 *ᵥ θ + c_1) η θ_0 =
        θ_0 - η • ((M_0 *ᵥ θ_0 + c_0) + (M_1 *ᵥ θ_0 + c_1)) + (η ^ 2) • (M_1 *ᵥ (M_0 *ᵥ θ_0 + c_0)) := by
    intro M_0 M_1 c_0 c_1
    have h2 : epochStep (fun (j : Fin 2) θ => if j = 0 then M_0 *ᵥ θ + c_0 else M_1 *ᵥ θ + c_1) η θ_0 =
        (θ_0 - η • (M_0 *ᵥ θ_0 + c_0)) - η • (M_1 *ᵥ (θ_0 - η • (M_0 *ᵥ θ_0 + c_0)) + c_1) := by
      simp [epochStep, epochInnerTraj]
    rw [h2, Matrix.mulVec_sub, Matrix.mulVec_smul]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hfwd : epochStep g_fwd η θ_0 = θ_0 - η • (g_0 θ_0 + g_1 θ_0) + (η ^ 2) • (A_1 *ᵥ g_0 θ_0) := hgen A_0 A_1 b_0 b_1
  have hrev : epochStep g_rev η θ_0 = θ_0 - η • (g_1 θ_0 + g_0 θ_0) + (η ^ 2) • (A_0 *ᵥ g_1 θ_0) := hgen A_1 A_0 b_1 b_0
  have hhol : epochHolonomyDefect g_fwd η θ_0 = -η • (A_1 *ᵥ g_0 θ_0) := by
    have h0 : g_fwd 0 (epochInnerTraj g_fwd η θ_0 0) = g_0 θ_0 := by simp [epochInnerTraj, g_fwd]
    have h1 : g_fwd 1 (epochInnerTraj g_fwd η θ_0 1) = g_1 (θ_0 - η • g_0 θ_0) := by simp [epochInnerTraj, g_fwd]
    rw [epochHolonomyDefect, Fin.sum_univ_two]
    change (g_fwd 0 (epochInnerTraj g_fwd η θ_0 0) - g_fwd 0 θ_0) + (g_fwd 1 (epochInnerTraj g_fwd η θ_0 1) - g_fwd 1 θ_0) = _
    rw [h0, h1, show g_fwd 0 θ_0 = g_0 θ_0 by simp [g_fwd], show g_fwd 1 θ_0 = g_1 θ_0 by simp [g_fwd]]
    dsimp only [g_1]; rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdiff : epochStep g_fwd η θ_0 - epochStep g_rev η θ_0 = (η ^ 2) • (A_1 *ᵥ g_0 θ_0 - A_0 *ᵥ g_1 θ_0) := by
    rw [hfwd, hrev]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, hhol, hdiff, fun hb0 hb1 => ?_⟩
  · rw [hfwd]; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · rw [hdiff]; simp only [g_0, g_1, hb0, hb1, add_zero, Matrix.sub_mulVec, Matrix.mulVec_mulVec]

/-! ### Section 3: Algebraic Grönwall-Free `O(K² η²)` Epoch Commutator Upper Bounds -/

private lemma vecNorm_neg {p : ℕ} (v : Fin p → ℝ) : vecNorm (-v) = vecNorm v := by
  simpa using vecNorm_smul (-1 : ℝ) v

private lemma sum_vecNorm_le_sqrt_card_mul_sqrt_sum_sq {K p : ℕ} (v : Fin K → (Fin p → ℝ)) :
    (∑ i : Fin K, vecNorm (v i)) ≤ Real.sqrt (K : ℝ) * Real.sqrt (∑ i : Fin K, vecNormSq (v i)) := by
  have hsum_nn : 0 ≤ ∑ i : Fin K, vecNorm (v i) := Finset.sum_nonneg fun i _ => vecNorm_nonneg (v i)
  have hcs : (∑ i : Fin K, vecNorm (v i)) ^ 2 ≤ (K : ℝ) * ∑ i : Fin K, vecNormSq (v i) := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq_vecNorm] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin K => (1 : ℝ)) (fun i => vecNorm (v i))
  rw [← Real.sqrt_sq hsum_nn, ← Real.sqrt_mul (Nat.cast_nonneg K)]; exact Real.sqrt_le_sqrt hcs

/-- **Algebraic Grönwall-Free Epoch Commutator Bound (`epoch_commutator_deterministic_bound`)**:
Under epoch learning rate `η_ep ≥ 0` with `η_ep * L_g ≤ 1 / 2` (linear-scaling batch step
`η = η_ep / K`), proves without `Real.exp` the inner radius `2 (η_ep / K) ∑ ‖g_i‖` and the
commutator bounds `2 L_g η_ep ∑ ‖g_i‖` and `2 L_g η_ep √K √(∑ ‖g_i‖²)`. -/
theorem epoch_commutator_deterministic_bound {K p : ℕ} (hK : 1 ≤ K)
    (g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ)) (θ_0 : Fin p → ℝ)
    {η_ep L_g : ℝ} (hη : 0 ≤ η_ep) (hLg : 0 ≤ L_g) (hboot : η_ep * L_g ≤ 1 / 2)
    (hLip : ∀ (j : Fin K) (θ₁ θ₂ : Fin p → ℝ), vecNorm (g_batch j θ₁ - g_batch j θ₂) ≤ L_g * vecNorm (θ₁ - θ₂)) :
    let η : ℝ := η_ep / (K : ℝ)
    (∀ n ≤ K, vecNorm (epochInnerTraj g_batch η θ_0 n - θ_0) ≤ 2 * η * ∑ i : Fin K, vecNorm (g_batch i θ_0)) ∧
    vecNorm (epochHolonomyDefect g_batch η θ_0) ≤ 2 * L_g * η_ep * ∑ i : Fin K, vecNorm (g_batch i θ_0) ∧
    vecNorm (epochHolonomyDefect g_batch η θ_0) ≤
      2 * L_g * η_ep * Real.sqrt (K : ℝ) * Real.sqrt (∑ i : Fin K, vecNormSq (g_batch i θ_0)) := by
  intro η
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKη : (K : ℝ) * η = η_ep := mul_div_cancel₀ η_ep hK_pos.ne'
  have hη_nn : 0 ≤ η := div_nonneg hη hK_pos.le
  set S_0 : ℝ := ∑ i : Fin K, vecNorm (g_batch i θ_0)
  have hS0_nn : 0 ≤ S_0 := Finset.sum_nonneg fun i _ => vecNorm_nonneg _
  set R_max : ℝ := 2 * η * S_0; have hR_nn : 0 ≤ R_max := by positivity
  let D : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, if h : i < K then vecNorm (g_batch ⟨i, h⟩ θ_0) else 0
  have hD_le : ∀ n ≤ K, D n ≤ S_0 := fun n hn => by
    have hK_eq : D K = S_0 := by
      dsimp only [D, S_0]; rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < K then vecNorm (g_batch ⟨i, h⟩ θ_0) else 0)]
      exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    rw [← hK_eq]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun _ _ _ => by split_ifs <;> [exact vecNorm_nonneg _; exact le_rfl]
  have hcap : ∀ n ≤ K, η * D n + (n : ℝ) * (η * L_g * R_max) ≤ R_max := fun n hn => by
    have h1 := mul_le_mul_of_nonneg_left (hD_le n hn) hη_nn
    have h2 : (n : ℝ) * (η * L_g * R_max) ≤ (K : ℝ) * (η * L_g * R_max) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)
    have h3 : (K : ℝ) * (η * L_g * R_max) ≤ (1 / 2 : ℝ) * R_max := by
      rw [show (K : ℝ) * (η * L_g * R_max) = ((K : ℝ) * η * L_g) * R_max by ring, hKη]
      exact mul_le_mul_of_nonneg_right hboot hR_nn
    dsimp only [R_max] at h3 ⊢; linarith
  have hind : ∀ n ≤ K, vecNorm (epochInnerTraj g_batch η θ_0 n - θ_0) ≤ η * D n + (n : ℝ) * (η * L_g * R_max) := by
    intro n; induction n with
    | zero => intro _; simp [epochInnerTraj, D, vecNorm_zero]
    | succ n ih =>
        intro hn1; have hn_lt : n < K := Nat.lt_of_succ_le hn1
        have hih := ih (Nat.le_of_lt hn_lt); have hbound_n := hih.trans (hcap n (Nat.le_of_lt hn_lt))
        let j : Fin K := ⟨n, hn_lt⟩
        have hstep_eq : epochInnerTraj g_batch η θ_0 (n + 1) - θ_0 =
            (epochInnerTraj g_batch η θ_0 n - θ_0) - η • g_batch j θ_0 - η • (g_batch j (epochInnerTraj g_batch η θ_0 n) - g_batch j θ_0) := by
          dsimp only [epochInnerTraj, j]; simp only [hn_lt, ↓reduceDIte]; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        have h1 := vecNorm_sub_le ((epochInnerTraj g_batch η θ_0 n - θ_0) - η • g_batch j θ_0) (η • (g_batch j (epochInnerTraj g_batch η θ_0 n) - g_batch j θ_0))
        have h2 := vecNorm_sub_le (epochInnerTraj g_batch η θ_0 n - θ_0) (η • g_batch j θ_0)
        rw [vecNorm_smul, abs_of_nonneg hη_nn] at h1 h2; rw [← hstep_eq] at h1
        have hlip_j := (hLip j (epochInnerTraj g_batch η θ_0 n) θ_0).trans (mul_le_mul_of_nonneg_left hbound_n hLg)
        have hD_succ : D (n + 1) = D n + vecNorm (g_batch j θ_0) := by dsimp only [D, j]; rw [Finset.sum_range_succ]; simp [hn_lt]
        rw [hD_succ, Nat.cast_succ]; linarith [mul_le_mul_of_nonneg_left hlip_j hη_nn]
  have hinner_le : ∀ n ≤ K, vecNorm (epochInnerTraj g_batch η θ_0 n - θ_0) ≤ R_max := fun n hn => (hind n hn).trans (hcap n hn)
  have hhol_sum : vecNorm (epochHolonomyDefect g_batch η θ_0) ≤ 2 * L_g * η_ep * S_0 := by
    have hsum_le : (∑ j : Fin K, vecNorm (g_batch j (epochInnerTraj g_batch η θ_0 j.val) - g_batch j θ_0)) ≤ 2 * L_g * η_ep * S_0 :=
      (Finset.sum_le_sum fun j _ => (hLip j _ _).trans (mul_le_mul_of_nonneg_left (hinner_le j.val (Nat.le_of_lt j.isLt)) hLg)).trans_eq
        (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, R_max]
            rw [show (K : ℝ) * (L_g * (2 * η * S_0)) = 2 * L_g * ((K : ℝ) * η) * S_0 by ring, hKη])
    exact (vecNorm_sum_le Finset.univ _).trans hsum_le
  have hcs := sum_vecNorm_le_sqrt_card_mul_sqrt_sum_sq (fun i => g_batch i θ_0)
  exact ⟨hinner_le, hhol_sum, by linarith [mul_le_mul_of_nonneg_left hcs (show 0 ≤ 2 * L_g * η_ep by positivity)]⟩

/-- **Multiplicative Self-Bounding Epoch Commutator Ceiling (`epoch_commutator_multiplicative_bound`)**:
Under `η_ep * L_g ≤ 1 / 2` and `∑ j, ‖g_j(θ_0)‖² ≤ K (1 + M_var) ‖g_full(θ_0)‖²`,
`‖E_hol‖ ≤ 2 L_g η_ep K √(1 + M_var) ‖g_full(θ_0)‖`. -/
theorem epoch_commutator_multiplicative_bound {K p : ℕ} (hK : 1 ≤ K)
    (g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ)) (g_full : (Fin p → ℝ) → (Fin p → ℝ))
    (θ_0 : Fin p → ℝ) {η_ep L_g M_var : ℝ}
    (hη : 0 ≤ η_ep) (hLg : 0 ≤ L_g) (hM_var : 0 ≤ M_var) (hboot : η_ep * L_g ≤ 1 / 2)
    (hLip : ∀ (j : Fin K) (θ₁ θ₂ : Fin p → ℝ), vecNorm (g_batch j θ₁ - g_batch j θ₂) ≤ L_g * vecNorm (θ₁ - θ₂))
    (hvar : (∑ j : Fin K, vecNormSq (g_batch j θ_0)) ≤ (K : ℝ) * (1 + M_var) * vecNormSq (g_full θ_0)) :
    vecNorm (epochHolonomyDefect g_batch (η_ep / (K : ℝ)) θ_0) ≤
      2 * L_g * η_ep * (K : ℝ) * Real.sqrt (1 + M_var) * vecNorm (g_full θ_0) := by
  have hrms := (epoch_commutator_deterministic_bound hK g_batch θ_0 hη hLg hboot hLip).2.2
  have hsqrt_le : Real.sqrt (∑ i : Fin K, vecNormSq (g_batch i θ_0)) ≤
      Real.sqrt (K : ℝ) * Real.sqrt (1 + M_var) * vecNorm (g_full θ_0) :=
    (Real.sqrt_le_sqrt hvar).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Nat.cast_nonneg K), vecNorm])
  have hmul := mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ 2 * L_g * η_ep * Real.sqrt (K : ℝ) by positivity)
  have hrms' : vecNorm (epochHolonomyDefect g_batch (η_ep / (K : ℝ)) θ_0) ≤
      2 * L_g * η_ep * (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) * Real.sqrt (1 + M_var) * vecNorm (g_full θ_0) := by linarith
  rwa [Real.mul_self_sqrt (Nat.cast_nonneg K)] at hrms'

/-! ### Section 4: Deterministic Epoch-Partition Bregman Descent & Finite-Time Arrival -/

/-- **Deterministic 1-Epoch Bregman Descent (`deterministic_epoch_one_step_descent`)**:
Under `K`-free and `ε_goal`-free epoch learning rate `η_ep ≥ 0` with
`2 L_g η_ep √(1 + M_var) ≤ 1 / 4` and `η_ep L_loss ≤ 1 / 4`,
`loss (epochStep g_batch (η_ep / K) θ_0) ≤ loss θ_0 - (η_ep / 2) ‖g_full θ_0‖²`. -/
theorem deterministic_epoch_one_step_descent {N K B_sz p : ℕ}
    (P : EpochPartition N K B_sz) (loss : (Fin p → ℝ) → ℝ)
    (g_samp : Fin N → (Fin p → ℝ) → (Fin p → ℝ)) (θ_0 : Fin p → ℝ)
    {η_ep L_g L_loss M_var : ℝ} (hη : 0 ≤ η_ep) (hLg : 0 ≤ L_g) (hL_loss : 0 ≤ L_loss) (hM_var : 0 ≤ M_var)
    (hη_hol : 2 * L_g * η_ep * Real.sqrt (1 + M_var) ≤ 1 / 4) (hη_quad : η_ep * L_loss ≤ 1 / 4)
    (hsmooth : ∀ (θ Δ : Fin p → ℝ),
      loss (θ + Δ) ≤ loss θ + fullGrad (fun i => g_samp i θ) ⬝ᵥ Δ + (L_loss / 2) * vecNormSq Δ)
    (hLip : ∀ (j : Fin K) (θ₁ θ₂ : Fin p → ℝ),
      vecNorm (batchGrad P (fun i => g_samp i θ₁) j - batchGrad P (fun i => g_samp i θ₂) j) ≤ L_g * vecNorm (θ₁ - θ₂))
    (hvar : (∑ j : Fin K, vecNormSq (batchGrad P (fun i => g_samp i θ_0) j)) ≤
      (K : ℝ) * (1 + M_var) * vecNormSq (fullGrad (fun i => g_samp i θ_0))) :
    let g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ) := fun j θ => batchGrad P (fun i => g_samp i θ) j
    let g_full : (Fin p → ℝ) → (Fin p → ℝ) := fun θ => fullGrad (fun i => g_samp i θ)
    loss (epochStep g_batch (η_ep / (K : ℝ)) θ_0) ≤ loss θ_0 - (η_ep / 2) * vecNormSq (g_full θ_0) := by
  intro g_batch g_full
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by have := P.hK; omega : 0 < K)
  set η : ℝ := η_ep / (K : ℝ)
  have hKη : (K : ℝ) * η = η_ep := mul_div_cancel₀ η_ep hK_pos.ne'
  have hη_nn : 0 ≤ η := div_nonneg hη hK_pos.le
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (1 + M_var) := by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + M_var by linarith)
  have hboot : η_ep * L_g ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_left hsqrt1 (show 0 ≤ 2 * L_g * η_ep by positivity)]
  have hhol := epoch_commutator_multiplicative_bound P.hK g_batch g_full θ_0 hη hLg hM_var hboot hLip hvar
  set g := g_full θ_0; set E := epochHolonomyDefect g_batch η θ_0; set Δ := epochStep g_batch η θ_0 - θ_0
  have hΔ_eq : Δ = -η_ep • g - η • E := by
    have h := epoch_macro_step_commutator_identity P g_samp η θ_0; rwa [hKη] at h
  have hηE : η * vecNorm E ≤ (1 / 4 : ℝ) * (η_ep * vecNorm g) := by
    have hm := mul_le_mul_of_nonneg_left hhol hη_nn
    rw [show η * (2 * L_g * η_ep * (K : ℝ) * Real.sqrt (1 + M_var) * vecNorm g) =
      (2 * L_g * η_ep * Real.sqrt (1 + M_var)) * (((K : ℝ) * η) * vecNorm g) by ring, hKη] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right hη_hol (mul_nonneg hη (vecNorm_nonneg g)))
  have hgg_eq : g ⬝ᵥ g = vecNormSq g := Finset.sum_congr rfl fun i _ => (sq (g i)).symm
  have hlin : g ⬝ᵥ Δ ≤ -(3 / 4 : ℝ) * η_ep * vecNormSq g := by
    have hexp : g ⬝ᵥ Δ = -η_ep * vecNormSq g + η * (g ⬝ᵥ (-E)) := by
      rw [hΔ_eq, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_neg, smul_eq_mul, smul_eq_mul, hgg_eq]; ring
    have hcs : g ⬝ᵥ (-E) ≤ vecNorm g * vecNorm E := by simpa [vecNorm_neg] using dotProduct_le_vecNorm_mul g (-E)
    have h1 := mul_le_mul_of_nonneg_left hcs hη_nn; have h2 := mul_le_mul_of_nonneg_left hηE (vecNorm_nonneg g)
    rw [← sq_vecNorm g] at hexp ⊢; nlinarith
  have hΔ_norm : vecNorm Δ ≤ (5 / 4 : ℝ) * (η_ep * vecNorm g) := by
    rw [hΔ_eq]; have htri := vecNorm_sub_le (-η_ep • g) (η • E)
    rw [vecNorm_smul, abs_neg, abs_of_nonneg hη, vecNorm_smul, abs_of_nonneg hη_nn] at htri; linarith
  have hΔ_sq : vecNormSq Δ ≤ (25 / 16 : ℝ) * η_ep ^ 2 * vecNormSq g := by
    have hsq := pow_le_pow_left₀ (vecNorm_nonneg Δ) hΔ_norm 2; rw [sq_vecNorm] at hsq; rw [← sq_vecNorm g]; nlinarith
  have hquad : (L_loss / 2) * vecNormSq Δ ≤ (1 / 4 : ℝ) * η_ep * vecNormSq g := by
    have hgnn : 0 ≤ η_ep * vecNormSq g := mul_nonneg hη (vecNormSq_nonneg g)
    have h1 := mul_le_mul_of_nonneg_left hΔ_sq (show 0 ≤ L_loss / 2 by linarith)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_quad (by norm_num : (0 : ℝ) ≤ 25 / 32)) hgnn
    nlinarith
  have hsm := hsmooth θ_0 Δ; rw [add_sub_cancel] at hsm; linarith

/-- **100% Deterministic Finite-Time Epoch Arrival (`deterministic_epoch_bregman_arrival`)**:
Zero `δ_mb`, zero probability, `K`-free and `ε_goal`-free epoch learning rate `η_ep > 0`:
`∃ e_star ≤ Nat.ceil (2 * loss θ_0 / (η_ep * c_act)) + 1, loss (epochTraj g_batch (η_ep / K) θ_0 e_star) ≤ ε_goal`. -/
theorem deterministic_epoch_bregman_arrival {N K B_sz p : ℕ}
    (P : EpochPartition N K B_sz) (loss : (Fin p → ℝ) → ℝ)
    (g_samp : Fin N → (Fin p → ℝ) → (Fin p → ℝ)) (θ_0 : Fin p → ℝ)
    {η_ep L_g L_loss M_var c_act ε_goal : ℝ}
    (hη : 0 < η_ep) (hLg : 0 ≤ L_g) (hL_loss : 0 ≤ L_loss) (hM_var : 0 ≤ M_var) (hc_act : 0 < c_act)
    (hη_hol : 2 * L_g * η_ep * Real.sqrt (1 + M_var) ≤ 1 / 4)
    (hη_quad : η_ep * L_loss ≤ 1 / 4) (hloss_nn : ∀ θ : Fin p → ℝ, 0 ≤ loss θ)
    (hsmooth : ∀ (θ Δ : Fin p → ℝ),
      loss (θ + Δ) ≤ loss θ + fullGrad (fun i => g_samp i θ) ⬝ᵥ Δ + (L_loss / 2) * vecNormSq Δ)
    (hLip : ∀ (j : Fin K) (θ₁ θ₂ : Fin p → ℝ),
      vecNorm (batchGrad P (fun i => g_samp i θ₁) j - batchGrad P (fun i => g_samp i θ₂) j) ≤ L_g * vecNorm (θ₁ - θ₂))
    (hvar : ∀ θ : Fin p → ℝ, (∑ j : Fin K, vecNormSq (batchGrad P (fun i => g_samp i θ) j)) ≤
      (K : ℝ) * (1 + M_var) * vecNormSq (fullGrad (fun i => g_samp i θ)))
    (hact : ∀ θ : Fin p → ℝ, ε_goal < loss θ → c_act ≤ vecNormSq (fullGrad (fun i => g_samp i θ))) :
    let g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ) := fun j θ => batchGrad P (fun i => g_samp i θ) j
    ∃ e_star ≤ Nat.ceil (2 * loss θ_0 / (η_ep * c_act)) + 1,
      loss (epochTraj g_batch (η_ep / (K : ℝ)) θ_0 e_star) ≤ ε_goal := by
  intro g_batch
  set η : ℝ := η_ep / (K : ℝ)
  set E_max : ℕ := Nat.ceil (2 * loss θ_0 / (η_ep * c_act)) + 1
  set Δ_drop : ℝ := (η_ep / 2) * c_act; have hΔ_pos : 0 < Δ_drop := by dsimp only [Δ_drop]; positivity
  by_contra hno; push Not at hno
  have hone : ∀ e ∈ Finset.range E_max,
      loss (epochTraj g_batch η θ_0 (e + 1)) - loss (epochTraj g_batch η θ_0 e) ≤ -Δ_drop := fun e he => by
    have hdesc := deterministic_epoch_one_step_descent P loss g_samp (epochTraj g_batch η θ_0 e)
      hη.le hLg hL_loss hM_var hη_hol hη_quad hsmooth hLip (hvar _)
    have hmul := mul_le_mul_of_nonneg_left (hact _ (hno e (Finset.mem_range.mp he).le)) (show 0 ≤ η_ep / 2 by positivity)
    change loss (epochStep g_batch η (epochTraj g_batch η θ_0 e)) - loss (epochTraj g_batch η θ_0 e) ≤ -Δ_drop
    dsimp only [Δ_drop]; linarith
  have htele := Finset.sum_le_sum hone
  rw [Finset.sum_range_sub (fun e => loss (epochTraj g_batch η θ_0 e)) E_max,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htele
  have hceil : 2 * loss θ_0 / (η_ep * c_act) < (E_max : ℝ) := by
    have hle := Nat.le_ceil (2 * loss θ_0 / (η_ep * c_act)); dsimp only [E_max]; push_cast; linarith
  have hsimp : 2 * loss θ_0 / (η_ep * c_act) * Δ_drop = loss θ_0 := by
    dsimp only [Δ_drop]; field_simp [(by positivity : 0 < η_ep * c_act).ne']
  have hdrop_gt : loss θ_0 < (E_max : ℝ) * Δ_drop := by linarith [mul_lt_mul_of_pos_right hceil hΔ_pos]
  have hnn := hloss_nn (epochTraj g_batch η θ_0 E_max); simp only [epochTraj] at htele; linarith

/-- Direct `BregmanMarginLoss (Fin p)` bridge for `deterministic_epoch_bregman_arrival`. -/
theorem deterministic_epoch_bregmanMarginLoss_arrival {N K B_sz p : ℕ}
    (P : EpochPartition N K B_sz) (B : BregmanMarginLoss (Fin p))
    (g_samp : Fin N → (Fin p → ℝ) → (Fin p → ℝ)) (θ_0 : Fin p → ℝ)
    {η_ep L_g M_var c_act ε_goal : ℝ} (hη : 0 < η_ep) (hLg : 0 ≤ L_g) (hM_var : 0 ≤ M_var) (hc_act : 0 < c_act)
    (hgrad_eq : ∀ θ : Fin p → ℝ, B.grad θ = fullGrad (fun i => g_samp i θ))
    (hη_hol : 2 * L_g * η_ep * Real.sqrt (1 + M_var) ≤ 1 / 4) (hη_quad : η_ep * B.L_smooth ≤ 1 / 4)
    (hLip : ∀ (j : Fin K) (θ₁ θ₂ : Fin p → ℝ),
      vecNorm (batchGrad P (fun i => g_samp i θ₁) j - batchGrad P (fun i => g_samp i θ₂) j) ≤ L_g * vecNorm (θ₁ - θ₂))
    (hvar : ∀ θ : Fin p → ℝ, (∑ j : Fin K, vecNormSq (batchGrad P (fun i => g_samp i θ) j)) ≤
      (K : ℝ) * (1 + M_var) * vecNormSq (B.grad θ))
    (hact : ∀ θ : Fin p → ℝ, ε_goal < B.loss θ → c_act ≤ vecNormSq (B.grad θ)) :
    let g_batch : Fin K → (Fin p → ℝ) → (Fin p → ℝ) := fun j θ => batchGrad P (fun i => g_samp i θ) j
    ∃ e_star ≤ Nat.ceil (2 * B.loss θ_0 / (η_ep * c_act)) + 1,
      B.loss (epochTraj g_batch (η_ep / (K : ℝ)) θ_0 e_star) ≤ ε_goal :=
  deterministic_epoch_bregman_arrival P B.loss g_samp θ_0 hη hLg B.hL_pos.le hM_var hc_act hη_hol hη_quad
    B.loss_nonneg (fun θ Δ => by
      have hq := B.bregman_quad_upper θ Δ
      have hdot : Δ ⬝ᵥ Δ = vecNormSq Δ := Finset.sum_congr rfl fun i _ => (sq (Δ i)).symm
      rw [hgrad_eq θ, hdot] at hq; linarith)
    hLip (fun θ => by simpa [hgrad_eq θ] using hvar θ) (fun θ hlt => by simpa [hgrad_eq θ] using hact θ hlt)

/-! ### Section 5: Concrete Non-Vacuous `N = 8, K = 2, B_sz = 4` Witness -/

/-- Concrete without-replacement epoch partition of `Fin 8` into `K = 2` disjoint mini-batches
of size `B_sz = 4`: `{0, 1, 2, 3}` and `{4, 5, 6, 7}`. -/
def witnessPartition8 : EpochPartition 8 2 4 where
  batches := fun j =>
    if j = 0 then Finset.univ.filter (fun i : Fin 8 => i.val < 4)
    else Finset.univ.filter (fun i : Fin 8 => 4 ≤ i.val)
  hK := by omega
  hB := by omega
  disjoint := by intro a b hab; fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide
  cover := by decide
  card_eq := by decide

/-- **Concrete Non-Vacuous `N = 8, K = 2, B_sz = 4` Witness**:
Non-commuting Hessians `A_0 = !![3, 1; 1, 1]`, `A_1 = !![1, -1; -1, 1]` over `witnessPartition8`,
`loss θ = θ₀² + (1/2) θ₁²`, `θ_0 = ![1, 1]`, `ε_goal = 1/4 < 3/2`, `η_ep = 1/64` (`η = 1/128`). -/
theorem witness_eight_sample_two_batch_epoch_arrival :
    let A_0 : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, 1]
    let A_1 : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
    let g_samp : Fin 8 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun i θ => if i.val < 4 then A_0 *ᵥ θ else A_1 *ᵥ θ
    let g_batch : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun j θ => batchGrad witnessPartition8 (fun i => g_samp i θ) j
    let g_rev : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun j θ => if j = 0 then g_batch 1 θ else g_batch 0 θ
    let g_full : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun θ => fullGrad (fun i => g_samp i θ)
    let loss : (Fin 2 → ℝ) → ℝ := fun θ => (θ 0) ^ 2 + (1 / 2 : ℝ) * (θ 1) ^ 2
    let θ_0 : Fin 2 → ℝ := ![1, 1]
    let η_ep : ℝ := 1 / 64
    let η : ℝ := η_ep / (2 : ℝ)
    (∀ θ, (∑ j : Fin 2, g_batch j θ) = (2 : ℝ) • g_full θ) ∧ (1 / 4 : ℝ) < loss θ_0 ∧
    epochHolonomyDefect g_batch η θ_0 ≠ 0 ∧ epochStep g_batch η θ_0 ≠ epochStep g_rev η θ_0 ∧
    ∃ e_star ≤ Nat.ceil (2 * loss θ_0 / (η_ep * (1 / 2 : ℝ))) + 1,
      loss (epochTraj g_batch η θ_0 e_star) ≤ 1 / 4 := by
  intro A_0 A_1 g_samp g_batch g_rev g_full loss θ_0 η_ep η
  have hbatch : ∀ (j : Fin 2) (θ : Fin 2 → ℝ), g_batch j θ = (if j = 0 then A_0 else A_1) *ᵥ θ := fun j θ => by
    have hcongr : (∑ i ∈ witnessPartition8.batches j, g_samp i θ) =
        ∑ _i ∈ witnessPartition8.batches j, (if j = 0 then A_0 else A_1) *ᵥ θ :=
      Finset.sum_congr rfl fun i hi => by
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
        · simp [g_samp, show i.val < 4 by simpa [witnessPartition8] using hi]
        · simp [g_samp, Nat.not_lt.mpr (show 4 ≤ i.val by simpa [witnessPartition8] using hi)]
    have hsum : (∑ i ∈ witnessPartition8.batches j, g_samp i θ) = (4 : ℝ) • ((if j = 0 then A_0 else A_1) *ᵥ θ) := by
      rw [hcongr, Finset.sum_const, witnessPartition8.card_eq j]; ext k; simp [nsmul_eq_mul]
    simp only [g_batch, batchGrad, hsum, smul_smul]; norm_num
  have hpart : ∀ θ, (∑ j : Fin 2, g_batch j θ) = (2 : ℝ) • g_full θ :=
    fun θ => epoch_partition_sum_eq_full_grad witnessPartition8 (fun i => g_samp i θ)
  have hfull_eq : ∀ θ, g_full θ = ![2 * θ 0, θ 1] := fun θ => by
    have h2 := hpart θ; rw [Fin.sum_univ_two, hbatch 0, hbatch 1] at h2
    ext k; have hk := congr_fun h2 k
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl <;> (
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte, one_ne_zero, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, A_0, A_1, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hk ⊢; linarith)
  have hgb_eq : g_batch = fun j θ => if j = 0 then A_0 *ᵥ θ + 0 else A_1 *ᵥ θ + 0 := by
    funext j θ; rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> simp [hbatch]
  have hgr_eq : g_rev = fun j θ => if j = 0 then A_1 *ᵥ θ + 0 else A_0 *ᵥ θ + 0 := by
    funext j θ; rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;> simp [g_rev, hbatch]
  have hlevy := two_batch_discrete_levy_commutator A_0 A_1 0 0 θ_0 η
  have hhol_ne : epochHolonomyDefect g_batch η θ_0 ≠ 0 := by
    rw [hgb_eq, hlevy.2.1]; intro h0; have h00 := congr_fun h0 0
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      A_0, A_1, θ_0, η, η_ep, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00; norm_num at h00
  have hrev_ne : epochStep g_batch η θ_0 ≠ epochStep g_rev η θ_0 := by
    intro heq; have hsub : epochStep g_batch η θ_0 - epochStep g_rev η θ_0 = 0 := sub_eq_zero.mpr heq
    rw [hgb_eq, hgr_eq, hlevy.2.2.1] at hsub; have h00 := congr_fun hsub 0
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_zero, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, A_0, A_1, θ_0, η, η_ep, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00; norm_num at h00
  have harr := deterministic_epoch_bregman_arrival witnessPartition8 loss g_samp θ_0
    (η_ep := η_ep) (L_g := 4) (L_loss := 2) (M_var := 3) (c_act := 1 / 2) (ε_goal := 1 / 4)
    (by dsimp [η_ep]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have h4 : Real.sqrt (1 + 3 : ℝ) = 2 := by rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        dsimp [η_ep]; rw [h4]; norm_num)
    (by dsimp [η_ep]; norm_num) (fun θ => by dsimp [loss]; positivity)
    (fun θ Δ => by
      rw [show fullGrad (fun i => g_samp i θ) = ![2 * θ 0, θ 1] from hfull_eq θ]
      simp only [loss, dotProduct, vecNormSq, Pi.add_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [sq_nonneg (Δ 1)])
    (fun j θ₁ θ₂ => by
      have hdiff : batchGrad witnessPartition8 (fun i => g_samp i θ₁) j -
          batchGrad witnessPartition8 (fun i => g_samp i θ₂) j = (if j = 0 then A_0 else A_1) *ᵥ (θ₁ - θ₂) := by
        simpa [g_batch, Matrix.mulVec_sub] using congrArg₂ (· - ·) (hbatch j θ₁) (hbatch j θ₂)
      rw [hdiff]
      have hsq : vecNormSq ((if j = 0 then A_0 else A_1) *ᵥ (θ₁ - θ₂)) ≤ (4 : ℝ) ^ 2 * vecNormSq (θ₁ - θ₂) := by
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
        · simp only [↓reduceIte, vecNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A_0,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [sq_nonneg ((θ₁ - θ₂) 0 - 2 * (θ₁ - θ₂) 1), sq_nonneg ((θ₁ - θ₂) 0), sq_nonneg ((θ₁ - θ₂) 1)]
        · simp only [one_ne_zero, ↓reduceIte, vecNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
            A_1, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          nlinarith [sq_nonneg ((θ₁ - θ₂) 0 + (θ₁ - θ₂) 1), sq_nonneg ((θ₁ - θ₂) 0), sq_nonneg ((θ₁ - θ₂) 1)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), vecNorm]))
    (fun θ => by
      rw [Fin.sum_univ_two, show batchGrad witnessPartition8 (fun i => g_samp i θ) 0 = A_0 *ᵥ θ by simpa using hbatch 0 θ,
        show batchGrad witnessPartition8 (fun i => g_samp i θ) 1 = A_1 *ᵥ θ by simpa using hbatch 1 θ,
        show fullGrad (fun i => g_samp i θ) = ![2 * θ 0, θ 1] from hfull_eq θ]
      simp only [Nat.cast_ofNat, vecNormSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A_0, A_1,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (2 * θ 0 - θ 1), sq_nonneg (θ 0), sq_nonneg (θ 1)])
    (fun θ hlt => by
      rw [show fullGrad (fun i => g_samp i θ) = ![2 * θ 0, θ 1] from hfull_eq θ]
      simp only [loss, vecNormSq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hlt ⊢
      nlinarith [sq_nonneg (θ 0)])
  refine ⟨hpart, ?_, hhol_ne, hrev_ne, by simpa [η] using harr⟩
  simp only [loss, θ_0, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

end
end Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
end
