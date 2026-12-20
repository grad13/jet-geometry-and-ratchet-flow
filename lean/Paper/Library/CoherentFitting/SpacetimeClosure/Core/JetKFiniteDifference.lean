module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Sum
public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity

/-!
# JetWaveletClosure.Core: Order-k Finite-Difference Algebra & Vandermonde Floor
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity

noncomputable section
set_option autoImplicit false

/-! ## Part 1: Arbitrary-Order `k` Discrete Jet Operator `jetK` & Binomial Stencil Algebra -/

/-- At order `k = 2`, the forward jet `jetK σ h 2 z` equals the centered 2-jet `jet2 σ h (z + h)`. -/
theorem jetK_two_eq_jet2_shifted (σ : ℝ → ℝ) (h z : ℝ) :
    jetK σ h 2 z = jet2 σ h (z + h) := by
  simp only [jetK, jet2]; rw [add_sub_cancel_right]; ring

/-- Additivity of `jetK`. -/
theorem jetK_add (f g : ℝ → ℝ) (h : ℝ) : ∀ (k : ℕ) (z : ℝ), jetK (fun u => f u + g u) h k z = jetK f h k z + jetK g h k z
  | 0, _ => rfl | k + 1, z => by simp only [jetK, jetK_add f g h k]; ring
/-- Subtraction linearity of `jetK`. -/
theorem jetK_sub (f g : ℝ → ℝ) (h : ℝ) : ∀ (k : ℕ) (z : ℝ), jetK (fun u => f u - g u) h k z = jetK f h k z - jetK g h k z
  | 0, _ => rfl | k + 1, z => by simp only [jetK, jetK_sub f g h k]; ring
/-- Scalar homogeneity of `jetK`. -/
theorem jetK_const_mul (c : ℝ) (f : ℝ → ℝ) (h : ℝ) : ∀ (k : ℕ) (z : ℝ), jetK (fun u => c * f u) h k z = c * jetK f h k z
  | 0, _ => rfl | k + 1, z => by simp only [jetK, jetK_const_mul c f h k]; ring
/-- Finite-sum linearity of `jetK`. -/
theorem jetK_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (h : ℝ) :
    ∀ (k : ℕ) (z : ℝ), jetK (fun u => ∑ i ∈ s, f i u) h k z = ∑ i ∈ s, jetK (f i) h k z
  | 0, _ => rfl | k + 1, z => by simp only [jetK, jetK_finset_sum s f h k, ← Finset.sum_sub_distrib]
/-- Vanishing of `jetK` on `0`. -/
theorem jetK_zero_fn (h : ℝ) : ∀ (k : ℕ) (z : ℝ), jetK (fun _ => (0 : ℝ)) h k z = 0
  | 0, _ => rfl | k + 1, _ => by simp [jetK, jetK_zero_fn h k]
/-- Commutation `Δ_h^(k+1) σ = Δ_h^(k) (Δ_h^(1) σ)`. -/
theorem jetK_succ_apply_diff (σ : ℝ → ℝ) (h : ℝ) :
    ∀ (k : ℕ) (z : ℝ), jetK σ h (k + 1) z = jetK (fun u => σ (u + h) - σ u) h k z
  | 0, _ => rfl
  | k + 1, z => by change jetK σ h (k + 1) (z + h) - jetK σ h (k + 1) z = _; rw [jetK_succ_apply_diff σ h k (z + h), jetK_succ_apply_diff σ h k z]; rfl

/-- **Closed Binomial Stencil Formula**:
`Δ_h^(k) σ(z) = ∑_{r=0}^k (-1)^(k - r) C(k, r) σ(z + r h)`. -/
theorem jetK_eq_binomial_sum (σ : ℝ → ℝ) (h : ℝ) :
    ∀ (k : ℕ) (z : ℝ),
      jetK σ h k z =
        ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) * σ (z + (r : ℝ) * h)
  | 0, z => by simp [jetK]
  | k + 1, z => by
      rw [jetK, jetK_eq_binomial_sum σ h k (z + h), jetK_eq_binomial_sum σ h k z]
      rw [Finset.sum_range_succ (fun r => (-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) * σ ((z + h) + (r : ℝ) * h)) k]
      rw [Finset.sum_range_succ' (fun r => (-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) * σ (z + (r : ℝ) * h)) k]
      rw [Finset.sum_range_succ (fun r => (-1 : ℝ) ^ (k + 1 - r) * (Nat.choose (k + 1) r : ℝ) * σ (z + (r : ℝ) * h)) (k + 1)]
      rw [Finset.sum_range_succ' (fun r => (-1 : ℝ) ^ (k + 1 - r) * (Nat.choose (k + 1) r : ℝ) * σ (z + (r : ℝ) * h)) k]
      have hmid :
          (∑ r ∈ Finset.range k, (-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ) * σ ((z + h) + (r : ℝ) * h)) -
            (∑ r ∈ Finset.range k, (-1 : ℝ) ^ (k - (r + 1)) * (Nat.choose k (r + 1) : ℝ) * σ (z + ((r + 1 : ℕ) : ℝ) * h)) =
          ∑ r ∈ Finset.range k,
            (-1 : ℝ) ^ (k + 1 - (r + 1)) * (Nat.choose (k + 1) (r + 1) : ℝ) * σ (z + ((r + 1 : ℕ) : ℝ) * h) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrk : r < k := Finset.mem_range.mp hr
        have harg : (z + h) + (r : ℝ) * h = z + ((r + 1 : ℕ) : ℝ) * h := by push_cast; ring
        have hexp : k - r = (k - (r + 1)) + 1 := by omega
        have hch : (Nat.choose (k + 1) (r + 1) : ℝ) = (Nat.choose k r : ℝ) + (Nat.choose k (r + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ k r
        rw [harg, Nat.succ_sub_succ, hch, hexp, pow_succ]; ring
      have htop : (z + h) + (k : ℝ) * h = z + ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.choose_zero_right, Nat.cast_zero, zero_mul, add_zero, htop]
      rw [pow_succ (-1 : ℝ) k]; linarith

/-- **Exact Monomial Annihilation**: `Δ_h^(k) (u ↦ u^d) = 0` whenever `d < k`. -/
theorem jetK_monomial_lt_eq_zero (h : ℝ) :
    ∀ (k d : ℕ), d < k → ∀ z : ℝ, jetK (fun u => u ^ d) h k z = 0
  | 0, _, hd, _ => absurd hd (Nat.not_lt_zero _)
  | k + 1, 0, _, z => by rw [jetK_succ_apply_diff]; simpa using jetK_zero_fn h k z
  | k + 1, d + 1, hd, z => by
      rw [jetK_succ_apply_diff]
      have hdiff : (fun u : ℝ => (u + h) ^ (d + 1) - u ^ (d + 1)) =
          fun u : ℝ => ∑ j ∈ Finset.range (d + 1), (h ^ (d + 1 - j) * (Nat.choose (d + 1) j : ℝ)) * u ^ j := by
        ext u; rw [add_pow, Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hdiff, jetK_finset_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [jetK_const_mul,
        jetK_monomial_lt_eq_zero h k j (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.lt_succ_iff.mp hd)), mul_zero]

/-- **Exact Degree-`< k` Polynomial Annihilation**: every polynomial `∑_{d < k} c_d u^d` is in `ker Δ_h^(k)`. -/
theorem jetK_poly_lt_eq_zero (h : ℝ) (k : ℕ) (c : ℕ → ℝ) (z : ℝ) :
    jetK (fun u => ∑ d ∈ Finset.range k, c d * u ^ d) h k z = 0 := by
  rw [jetK_finset_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [jetK_const_mul, jetK_monomial_lt_eq_zero h k d (Finset.mem_range.mp hd) z, mul_zero]

/-- **Exact Affine Annihilation for All `k ≥ 2`**: every affine map `u ↦ α * u + β` is in `ker Δ_h^(k)`. -/
theorem jetK_affine_eq_zero (h : ℝ) {k : ℕ} (hk : 2 ≤ k) (α β z : ℝ) :
    jetK (fun u => α * u + β) h k z = 0 := by
  have hrew : (fun u : ℝ => α * u + β) = fun u : ℝ => α * u ^ 1 + β * u ^ 0 := by ext u; ring
  rw [hrew, jetK_add, jetK_const_mul, jetK_const_mul,
    jetK_monomial_lt_eq_zero h k 1 (by omega) z, jetK_monomial_lt_eq_zero h k 0 (by omega) z]
  ring

/-! ## Part 2: Unified Order-`k_*` (`k_* ≥ 2`) Mother-Wavelet Axiom `(M2)` & Vandermonde Floor -/

/-- **Vandermonde Binomial Norm Identity**: `∑_{r=0}^k C(k, r)^2 = C(2k, k)`. -/
theorem sum_choose_sq_eq_centralBinom (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℝ)) ^ 2 = (Nat.choose (2 * k) k : ℝ) := by
  have hnat : ∑ r ∈ Finset.range (k + 1), (Nat.choose k r) ^ 2 = Nat.choose (2 * k) k := by
    rw [two_mul, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose k i * Nat.choose k j) k]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Nat.choose_symm (Nat.le_of_lt_succ (Finset.mem_range.mp hr)), sq]
  exact_mod_cast hnat

private lemma vandermonde_floor_of_jetK_eq_zero (σ g : ℝ → ℝ) (k : ℕ) (h z : ℝ)
    (hg : jetK g h k z = 0) :
    (jetK σ h k z) ^ 2 / (Nat.choose (2 * k) k : ℝ) ≤
      ∑ r ∈ Finset.range (k + 1), (σ (z + (r : ℝ) * h) - g (z + (r : ℝ) * h)) ^ 2 := by
  have hpos : (0 : ℝ) < (Nat.choose (2 * k) k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hjet : jetK σ h k z = jetK (fun u => σ u - g u) h k z := by rw [jetK_sub, hg, sub_zero]
  have hcs : (jetK σ h k z) ^ 2 ≤
      (Nat.choose (2 * k) k : ℝ) *
        ∑ r ∈ Finset.range (k + 1), (σ (z + (r : ℝ) * h) - g (z + (r : ℝ) * h)) ^ 2 := by
    rw [hjet, jetK_eq_binomial_sum]
    refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
      (fun r => (-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ))
      (fun r => σ (z + (r : ℝ) * h) - g (z + (r : ℝ) * h))).trans_eq ?_
    have hnorm : ∑ r ∈ Finset.range (k + 1), ((-1 : ℝ) ^ (k - r) * (Nat.choose k r : ℝ)) ^ 2 =
        (Nat.choose (2 * k) k : ℝ) := by
      rw [← sum_choose_sq_eq_centralBinom k]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, ← pow_mul, mul_comm (k - r) 2, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hnorm]
  rw [div_le_iff₀ hpos, mul_comm]; exact hcs

/-- **Theorem 2A (Order-`k` Vandermonde Polynomial Nonlinearity Floor)**. -/
theorem orderK_vandermonde_polynomial_nonlinearity_floor (σ : ℝ → ℝ) (k : ℕ) (h z : ℝ) (c : ℕ → ℝ) :
    let P : ℝ → ℝ := fun u => ∑ d ∈ Finset.range k, c d * u ^ d
    (jetK σ h k z) ^ 2 / (Nat.choose (2 * k) k : ℝ) ≤
      ∑ r ∈ Finset.range (k + 1), (σ (z + (r : ℝ) * h) - P (z + (r : ℝ) * h)) ^ 2 := by
  intro P
  exact vandermonde_floor_of_jetK_eq_zero σ P k h z (jetK_poly_lt_eq_zero h k c z)

/-- Single-neuron `(M2)` affine stencil lower bound for `W.σ` at any `z ∈ W.S_active`. -/
lemma m2_active_affine_stencil_floor (W : OrderKJetMotherWavelet) {z : ℝ}
    (hz : z ∈ W.S_active) (α β : ℝ) :
    W.κ_wave ^ 2 / (Nat.choose (2 * W.k_star) W.k_star : ℝ) ≤
      ∑ r ∈ Finset.range (W.k_star + 1),
        (W.σ (z + (r : ℝ) * W.h) - (α * (z + (r : ℝ) * W.h) + β)) ^ 2 := by
  have hbinom_pos : (0 : ℝ) < (Nat.choose (2 * W.k_star) W.k_star : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hsq : W.κ_wave ^ 2 ≤ (jetK W.σ W.h W.k_star z) ^ 2 := by
    rw [← sq_abs (jetK W.σ W.h W.k_star z)]
    exact pow_le_pow_left₀ W.hκ_pos.le (W.hactive_floor z hz) 2
  exact (div_le_div_of_nonneg_right hsq hbinom_pos.le).trans
    (vandermonde_floor_of_jetK_eq_zero W.σ (fun u => α * u + β) W.k_star W.h z
      (jetK_affine_eq_zero W.h W.hk_ge_two α β z))

/-! ## Part 3: Automatic High-Jet-to-2-Jet Descent & Arbitrary-Depth (`L ≥ 1`) Parity Escape -/

/-- **Lemma 3A (Part 1 — High-Jet Composition Identity)**: `Δ_h^(d + 2) σ = Δ_h^(d) (Δ_h^(2) σ)`. -/
theorem jetK_shift_decomposition (σ : ℝ → ℝ) (h : ℝ) :
    ∀ (d : ℕ) (z : ℝ), jetK σ h (d + 2) z = jetK (fun u => jetK σ h 2 u) h d z
  | 0, _ => rfl
  | d + 1, z => by
      change jetK σ h (d + 2) (z + h) - jetK σ h (d + 2) z = _
      rw [jetK_shift_decomposition σ h d (z + h), jetK_shift_decomposition σ h d z]; rfl

/-- **Lemma 3A (Part 2 — Pigeonhole High-Jet-to-2-Jet Descent)**:
For every `d : ℕ` and `z : ℝ`, some shifted stencil point `z + (r + 1) h` (`r ≤ d`) satisfies
`|Δ_h^(d + 2) σ(z)| ≤ 2^d |jet2 σ h (z + (r + 1) h)|`. -/
theorem jetK_le_pow_two_mul_exists_jet2 (σ : ℝ → ℝ) (h : ℝ) (d : ℕ) (z : ℝ) :
    ∃ r ∈ Finset.range (d + 1),
      |jetK σ h (d + 2) z| ≤ (2 : ℝ) ^ d * |jet2 σ h (z + ((r : ℝ) + 1) * h)| := by
  let f : ℕ → ℝ := fun r => |jet2 σ h (z + ((r : ℝ) + 1) * h)|
  obtain ⟨r_max, hr_mem, hr_max⟩ :=
    Finset.exists_max_image (Finset.range (d + 1)) f ⟨0, Finset.mem_range.mpr (Nat.succ_pos d)⟩
  refine ⟨r_max, hr_mem, ?_⟩
  rw [jetK_shift_decomposition, jetK_eq_binomial_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ r ∈ Finset.range (d + 1),
      |(-1 : ℝ) ^ (d - r) * (Nat.choose d r : ℝ) * jetK σ h 2 (z + (r : ℝ) * h)| ≤
        (Nat.choose d r : ℝ) * f r_max := fun r hr => by
    rw [jetK_two_eq_jet2_shifted, show z + (r : ℝ) * h + h = z + ((r : ℝ) + 1) * h by ring,
      abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg (Nat.choose d r))]
    exact mul_le_mul_of_nonneg_left (hr_max r hr) (Nat.cast_nonneg _)
  have hsum_ch : ∑ r ∈ Finset.range (d + 1), (Nat.choose d r : ℝ) = (2 : ℝ) ^ d := by
    exact_mod_cast Nat.sum_range_choose d
  calc ∑ r ∈ Finset.range (d + 1),
        |(-1 : ℝ) ^ (d - r) * (Nat.choose d r : ℝ) * jetK σ h 2 (z + (r : ℝ) * h)|
      ≤ ∑ r ∈ Finset.range (d + 1), (Nat.choose d r : ℝ) * f r_max := Finset.sum_le_sum hterm
    _ = (∑ r ∈ Finset.range (d + 1), (Nat.choose d r : ℝ)) * f r_max := (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ d * f r_max := by rw [hsum_ch]

end
end Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
