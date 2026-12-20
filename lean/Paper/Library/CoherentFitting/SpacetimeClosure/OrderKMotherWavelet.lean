module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetKFiniteDifference

/-! # `Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet`
Unified Order-`k_*` Jet Mother-Wavelet `(M2)`.
Pure-Mathlib (`v4.35.0`), strictly limit-purged (limit-purged, `0` limits, `0` differential calculus)
formalization unifying arbitrary-order (`k_* ≥ 2`) localized discrete-jet mother-wavelet activations:
1. Arbitrary-order forward discrete jet `jetK`, binomial stencil expansion, and exact annihilation
   of all polynomials of degree `< k` (hence all affine maps for every `k ≥ 2`).
2. Unified `OrderKJetMotherWavelet` (`k_* ≥ 2`) single-axiom structure and Vandermonde
   `1 / Nat.choose (2 * k_*) k_*` polynomial and vector-affine nonlinearity floors.
3. Automatic pigeonhole high-jet-to-2-jet descent and arbitrary-depth (`L ≥ 1`) parity escape.
4. Quotient mother-wavelet dual frame `Ṽ^(k_*)_{j,a} = Δ_h^(k_*) σ(u_j) V_{j,a}` bulk Gram floor,
   two-sided (`±∞`) Pre-Layer RMSNorm planted-spike self-silencing across all `k_* ≥ 2`, and the
   unbounded piecewise-linear ramp `unitRamp z = max z 0` non-vacuity witness at `k_* = 3` (`φ_tail ≡ 0`). -/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
open Paper.Library.Common.LinearAlgebra

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity

noncomputable section
set_option autoImplicit false

private def relayChain (W_rel : Matrix (Fin 1) (Fin 1) ℝ) (b_rel : Fin 1 → ℝ) : ℕ → AffineHiddenStack 1 1
  | 0 => .single W_rel b_rel | k + 1 => .cons W_rel b_rel (relayChain W_rel b_rel k)
private lemma relayChain_depth (W_rel : Matrix (Fin 1) (Fin 1) ℝ) (b_rel : Fin 1 → ℝ) :
    ∀ k : ℕ, (relayChain W_rel b_rel k).stackDepth = k + 1
  | 0 => rfl | k + 1 => by simp [relayChain, AffineHiddenStack.stackDepth, relayChain_depth W_rel b_rel k]
private lemma relayChain_fixed (σ : ℝ → ℝ) (W_rel : Matrix (Fin 1) (Fin 1) ℝ) (b_rel : Fin 1 → ℝ)
    (v : Fin 1 → ℝ) (hv : (fun j => σ ((W_rel.mulVec v) j + b_rel j)) = v) :
    ∀ k : ℕ, evalM2Hidden σ (relayChain W_rel b_rel k) v = v
  | 0 => by simpa [relayChain, evalM2Hidden] using hv
  | k + 1 => by simp only [relayChain, evalM2Hidden, hv]; exact relayChain_fixed σ W_rel b_rel v hv k

private lemma jetK_congr_stencil {f g : ℝ → ℝ} {h : ℝ} {k : ℕ} {z : ℝ}
    (hfg : ∀ r ∈ Finset.range (k + 1), f (z + (r : ℝ) * h) = g (z + (r : ℝ) * h)) :
    jetK f h k z = jetK g h k z := by
  rw [jetK_eq_binomial_sum, jetK_eq_binomial_sum]
  exact Finset.sum_congr rfl fun r hr => by rw [hfg r hr]

private lemma parity_escape_of_jet2_ne_zero (W : OrderKJetMotherWavelet) {z_star : ℝ}
    (hjet : jet2 W.σ W.h z_star ≠ 0) (L : ℕ) (hL : 1 ≤ L) {ε_goal : ℝ} (hε : 0 < ε_goal) :
    ∃ (d_hid : ℕ) (layers : AffineHiddenStack 2 d_hid) (w_out : Fin d_hid → ℝ) (b_out : ℝ),
      layers.stackDepth = L ∧ parityLogisticRisk (evalM2MLP W.σ layers w_out b_out) < ε_goal := by
  let M := Real.log (2 / ε_goal)
  have hrisk_lt : ∀ f : (Fin 2 → ℝ) → ℝ, (∀ k : Fin 4, paritySign k * f (parityInput k) = M) →
      parityLogisticRisk f < ε_goal := fun f hf => by
    have hcongr : parityLogisticRisk f = Real.log (1 + Real.exp (-M)) := by
      unfold parityLogisticRisk
      simp [show ∀ k : Fin 4, -paritySign k * f (parityInput k) = -M from fun k => by linarith [hf k]]
    rw [hcongr, show Real.exp (-M) = ε_goal / 2 by
      dsimp [M]; rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hε), inv_div]]
    have hlt : 1 + ε_goal / 2 < Real.exp ε_goal :=
      (by linarith [Real.add_one_le_exp (ε_goal / 2)] : 1 + ε_goal / 2 ≤ Real.exp (ε_goal / 2)).trans_lt
        (Real.exp_lt_exp.mpr (by linarith))
    have hlog := Real.log_lt_log (by positivity) hlt; rwa [Real.log_exp] at hlog
  let W1 : Matrix (Fin 3) (Fin 2) ℝ := ![![W.h / 2, W.h / 2], ![0, 0], ![-W.h / 2, -W.h / 2]]
  let b1 : Fin 3 → ℝ := ![z_star, z_star, z_star]
  let vjet : Fin 3 → ℝ := ![1 / jet2 W.σ W.h z_star, -2 / jet2 W.σ W.h z_star, 1 / jet2 W.σ W.h z_star]
  have hu_eq : ∀ k : Fin 4, (∑ j : Fin 3, vjet j * W.σ ((W1.mulVec (parityInput k)) j + b1 j)) =
      (1 + paritySign k) / 2 := fun k => by
    fin_cases k <;> simp [Fin.sum_univ_three, W1, b1, vjet, parityInput, paritySign, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] <;>
      (field_simp [hjet]; unfold jet2
       try rw [show W.h + z_star = z_star + W.h by ring, show -W.h + z_star = z_star - W.h by ring]
       ring)
  rcases Nat.eq_or_lt_of_le hL with rfl | hL2
  · refine ⟨3, .single W1 b1, fun j => 2 * M * vjet j, -M, rfl, hrisk_lt _ fun k => ?_⟩
    simp only [evalM2MLP, evalM2Hidden]
    have hsum : (∑ j : Fin 3, 2 * M * vjet j * W.σ ((W1.mulVec (parityInput k)) j + b1 j)) =
        2 * M * ((1 + paritySign k) / 2) := by
      rw [← hu_eq k, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hs2 : paritySign k ^ 2 = 1 := by fin_cases k <;> norm_num [paritySign, parityInput]
    rw [hsum, show paritySign k * (2 * M * ((1 + paritySign k) / 2) + -M) = M * paritySign k ^ 2 by ring, hs2, mul_one]
  · have ⟨δ_r, hδ_ne⟩ : ∃ δ_r : ℝ, W.σ (z_star + δ_r) ≠ W.σ z_star := by
      by_contra hall; push Not at hall
      exact hjet (by
        have h1 := hall W.h
        have h2 := hall (-W.h)
        rw [← sub_eq_add_neg] at h2
        unfold jet2
        linarith)
    let Δσ := W.σ (z_star + δ_r) - W.σ z_star
    have hΔ_ne : Δσ ≠ 0 := sub_ne_zero.mpr hδ_ne
    let W2 : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j => δ_r * vjet j
    let b2 : Fin 1 → ℝ := fun _ => z_star
    let Wrel : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => δ_r / Δσ
    let brel : Fin 1 → ℝ := fun _ => z_star - δ_r * W.σ z_star / Δσ
    let wout : Fin 1 → ℝ := fun _ => 2 * M / Δσ
    let bout : ℝ := -M - 2 * M * W.σ z_star / Δσ
    have hstep2 : ∀ k : Fin 4,
        (fun i : Fin 1 => W.σ ((W2.mulVec (fun j => W.σ ((W1.mulVec (parityInput k)) j + b1 j))) i + b2 i)) =
          (fun _ : Fin 1 => W.σ z_star + Δσ * ((1 + paritySign k) / 2)) := fun k => by
      ext i; fin_cases i
      have hmv : (W2.mulVec (fun j => W.σ ((W1.mulVec (parityInput k)) j + b1 j))) 0 =
          δ_r * ((1 + paritySign k) / 2) := by
        rw [← hu_eq k]; simp [W2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
      simp only [Fin.zero_eta, Fin.isValue, hmv, b2]; fin_cases k <;> norm_num [paritySign, parityInput, Δσ] <;> ring_nf
    have hfix : ∀ k : Fin 4,
        (fun i : Fin 1 => W.σ ((Wrel.mulVec (fun _ => W.σ z_star + Δσ * ((1 + paritySign k) / 2))) i + brel i)) =
          (fun _ : Fin 1 => W.σ z_star + Δσ * ((1 + paritySign k) / 2)) := fun k => by
      ext i; fin_cases i
      have harg : (Wrel.mulVec (fun _ => W.σ z_star + Δσ * ((1 + paritySign k) / 2))) 0 + brel 0 =
          δ_r * ((1 + paritySign k) / 2) + z_star := by
        simp [Wrel, brel, Matrix.mulVec, dotProduct]; field_simp [hΔ_ne]; ring
      simp only [Fin.zero_eta, Fin.isValue, harg]; fin_cases k <;> norm_num [paritySign, parityInput, Δσ] <;> ring_nf
    have hread : ∀ k : Fin 4,
        paritySign k * ((∑ j : Fin 1, wout j * (W.σ z_star + Δσ * ((1 + paritySign k) / 2))) + bout) = M := fun k => by
      simp only [Fin.sum_univ_one, wout, bout]
      have hs2 : paritySign k ^ 2 = 1 := by fin_cases k <;> norm_num [paritySign, parityInput]
      rw [show (2 * M / Δσ) * (W.σ z_star + Δσ * ((1 + paritySign k) / 2)) + (-M - 2 * M * W.σ z_star / Δσ) =
        M * paritySign k by field_simp [hΔ_ne]; ring,
        show paritySign k * (M * paritySign k) = M * paritySign k ^ 2 by ring, hs2, mul_one]
    rcases Nat.eq_or_lt_of_le hL2 with rfl | _hL3
    · refine ⟨1, .cons W1 b1 (.single W2 b2), wout, bout, rfl, hrisk_lt _ fun k => ?_⟩
      have h2j := congrFun (hstep2 k)
      rw [evalM2MLP]; simp only [evalM2Hidden, h2j]; exact hread k
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = m + 3 := ⟨L - 3, by omega⟩
      refine ⟨1, .cons W1 b1 (.cons W2 b2 (relayChain Wrel brel m)), wout, bout,
        by simp [AffineHiddenStack.stackDepth, relayChain_depth], hrisk_lt _ fun k => ?_⟩
      rw [evalM2MLP]; simp only [evalM2Hidden, hstep2 k, relayChain_fixed W.σ Wrel brel _ (hfix k) m]; exact hread k

/-- Shifted 2-jet floor induced by an active point `z_star ∈ W.S_active` of an order-`k_*` mother wavelet. -/
lemma exists_shifted_twoJet_floor (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz : z_star ∈ W.S_active) :
    ∃ r ≤ W.k_star - 2,
      W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) ≤
        |jet2 W.σ W.h (z_star + ((r : ℝ) + 1) * W.h)| := by
  have hk_eq : W.k_star - 2 + 2 = W.k_star := Nat.sub_add_cancel W.hk_ge_two
  obtain ⟨r, hr_mem, hr_bound⟩ := jetK_le_pow_two_mul_exists_jet2 W.σ W.h (W.k_star - 2) z_star
  rw [hk_eq] at hr_bound
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (W.k_star - 2) := by positivity
  refine ⟨r, Nat.le_of_lt_succ (Finset.mem_range.mp hr_mem), ?_⟩
  rw [div_le_iff₀ hpow_pos, mul_comm]; exact (W.hactive_floor z_star hz).trans hr_bound

/-- **Theorem 3C (`OrderKJetMotherWavelet` Derived Active-Ball 1-Jet Secant & Stencil Contrast Floor)**:
From `z_star ∈ W.S_active` alone (`0` extra assumptions on `W.σ`), some shifted center
`z_2 = z_star + (r + 1) W.h` (`r ≤ k_* - 2`) satisfies `W.σ(z_2 + h) - W.σ(z_2 - h) ≥ κ_wave / 2^(k_* - 2) > 0`
and uniform 1-jet secant floor `symSecant W.σ W.h z ≥ κ_wave / (2^k_* * h) > 0` across the macroscopic
active ball `|z - z_2| ≤ κ_wave / (2^k_* * L_σ)`. -/
theorem _root_.Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.OrderKJetMotherWavelet.derived_active_ball_secant_floor
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz : z_star ∈ W.S_active) :
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    0 < w_min ∧ 0 < r_act ∧
      ∃ r ≤ W.k_star - 2,
        let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
        W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) ≤ W.σ (z_2 + W.h) - W.σ (z_2 - W.h) ∧
          2 * w_min ≤ symSecant W.σ W.h z_2 ∧
          (∀ z : ℝ, |z - z_2| ≤ r_act → w_min ≤ symSecant W.σ W.h z) := by
  intro w_min r_act
  have hκ := W.hκ_pos
  have hh := W.hh_pos
  have hL := W.hL_pos
  obtain ⟨r, hr_le, hjet2⟩ := exists_shifted_twoJet_floor W hz
  refine ⟨by dsimp [w_min]; positivity, by dsimp [r_act]; positivity, r, hr_le, ?_⟩
  intro z_2
  have ha : 0 ≤ W.σ (z_2 + W.h) - W.σ z_2 := sub_nonneg.mpr (W.hσ_mono _ _ (by linarith))
  have hb : 0 ≤ W.σ z_2 - W.σ (z_2 - W.h) := sub_nonneg.mpr (W.hσ_mono _ _ (by linarith))
  have hab : |jet2 W.σ W.h z_2| ≤ W.σ (z_2 + W.h) - W.σ (z_2 - W.h) := by
    rw [show jet2 W.σ W.h z_2 = (W.σ (z_2 + W.h) - W.σ z_2) - (W.σ z_2 - W.σ (z_2 - W.h)) by unfold jet2; ring]
    rw [abs_le]; constructor <;> linarith
  have hgap : W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) ≤ W.σ (z_2 + W.h) - W.σ (z_2 - W.h) := hjet2.trans hab
  have hpow : (2 : ℝ) ^ W.k_star = 4 * (2 : ℝ) ^ (W.k_star - 2) := by
    have hk : W.k_star = (W.k_star - 2) + 2 := (Nat.sub_add_cancel W.hk_ge_two).symm
    nth_rw 1 [hk]; rw [pow_add]; ring
  have hcenter : 2 * w_min ≤ symSecant W.σ W.h z_2 := by
    have h2h : 0 < 2 * W.h := by linarith
    unfold symSecant; rw [le_div_iff₀ h2h]
    have hlhs : 2 * w_min * (2 * W.h) = W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) := by
      dsimp [w_min]; rw [hpow]; field_simp [hh.ne']; ring
    rwa [hlhs]
  refine ⟨hgap, hcenter, fun z hz_ball => ?_⟩
  have hlip := (W.symSecant_regularity z_2 z).2
  have hdrop : |symSecant W.σ W.h z - symSecant W.σ W.h z_2| ≤ w_min := by
    refine hlip.trans ((mul_le_mul_of_nonneg_left hz_ball (div_nonneg hL.le hh.le)).trans_eq ?_)
    dsimp [r_act, w_min]; field_simp [hh.ne', hL.ne']
  linarith [(abs_le.mp hdrop).1]

/-! ## Part 4: Quotient Mother-Wavelet Dual Frame, Two-Sided RMSNorm Spike Silencing & Witness -/

/-- Nonnegative order-`k_*` mother-wavelet magnitude weight `|Δ_h^(k_*) σ(u)|`. -/
def motherWaveletWeight (W : OrderKJetMotherWavelet) (u : ℝ) : ℝ := |jetK W.σ W.h W.k_star u|

/-- Signed order-`k_*` quotient mother-wavelet dual frame `Ṽ^(k_*)_{j,a} = Δ_h^(k_*) σ(u_j) V_{j,a}`. -/
def motherWaveletDual (W : OrderKJetMotherWavelet) {m r : ℕ}
    (V : Matrix (Fin m) (Fin r) ℝ) (u : Fin m → ℝ) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun j a => jetK W.σ W.h W.k_star (u j) * V j a

/-- **Theorem 4A (`OrderKJetMotherWavelet` Quotient Annihilation, Bulk Gram & `±∞` Spike Silencing)**:
1. Polynomial quotient annihilation on any `(k_* + 1)`-stencil agreeing with a degree-`≤ k_* - 1` polynomial.
2. Active bulk Gram floor `RelLower (gram_U U V) (gram (motherWaveletDual W V u)) (W.κ_wave ^ 2)`.
3. Two-sided (`±∞`) Pre-Layer RMSNorm planted-spike self-silencing across all `k_* ≥ 2`. -/
theorem _root_.Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet.OrderKJetMotherWavelet.quotient_spike_silencing_and_bulk_gram
    (W : OrderKJetMotherWavelet) {m r : ℕ}
    (V C : Matrix (Fin m) (Fin r) ℝ) (u z : Fin m → ℝ)
    (U S : Finset (Fin m)) {γ γ_spike E_tot : ℝ} :
    (∀ (u_j : ℝ) (c : ℕ → ℝ),
      (∀ l ∈ Finset.range (W.k_star + 1),
        W.σ (u_j + (l : ℝ) * W.h) = ∑ d ∈ Finset.range W.k_star, c d * (u_j + (l : ℝ) * W.h) ^ d) →
      jetK W.σ W.h W.k_star u_j = 0) ∧
    ((∀ j ∈ U, u j ∈ W.S_active) →
      0 < W.κ_wave ^ 2 ∧
        RelLower (gram_U U V) (gram (motherWaveletDual W V u)) (W.κ_wave ^ 2)) ∧
    (0 < γ → 0 < rms z → rms z ≤ Real.sqrt E_tot →
      W.Z_tail ≤ (γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ) →
      (∀ j ∈ S, γ_spike * Real.sqrt (m : ℝ) ≤ |z j|) →
      (∀ j : Fin m, ∀ b : Fin r, |C j b| ≤ 1) →
      let M_dual := motherWaveletDual W V (rmsNorm γ z)
      let F_spike := M_dualᵀ * subsetProj S * C
      M_dualᵀ * C - F_spike = M_dualᵀ * subsetProj (Finset.univ \ S) * C ∧
        frobSq F_spike ≤
          (r : ℝ) * (S.card : ℝ) *
            (W.φ_tail ((γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ))) ^ 2 * frobSq V) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u_j c hpoly
    rw [jetK_congr_stencil (g := fun v => ∑ d ∈ Finset.range W.k_star, c d * v ^ d) hpoly]
    exact jetK_poly_lt_eq_zero W.h W.k_star c u_j
  · intro hU
    refine ⟨sq_pos_of_pos W.hκ_pos, fun x => ?_⟩
    dsimp only [Paper.Library.Common.GramLoewner.quadForm]
    rw [gram_U_quadForm, gram_quadForm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _)
    have hmul : ((motherWaveletDual W V u) *ᵥ x) j = jetK W.σ W.h W.k_star (u j) * (V *ᵥ x) j :=
      kernelDual_mulVec_apply (jetK W.σ W.h W.k_star) V u x j
    rw [hmul, mul_pow, ← sq_abs (jetK W.σ W.h W.k_star (u j))]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ W.hκ_pos.le (W.hactive_floor (u j) (hU j hj)) 2) (sq_nonneg _)
  · intro hγ hrms_pos hrms_le hZ_tail hS hC M_dual F_spike
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by subst hm0; simp [rms, msq] at hrms_pos
    have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)
    have hsqrt_E : 0 < Real.sqrt E_tot := lt_of_lt_of_le hrms_pos hrms_le
    have hγ_spike : 0 ≤ γ_spike := by
      by_contra hneg; push Not at hneg
      have hlt : (γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ) < 0 :=
        mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hγ hneg) hsqrt_E) hsqrt_m
      linarith [W.hZ_tail_nonneg]
    have hDecomp : M_dualᵀ * C - F_spike = M_dualᵀ * subsetProj (Finset.univ \ S) * C := by
      have h1 : M_dualᵀ * (subsetProj S + subsetProj (Finset.univ \ S)) * C = M_dualᵀ * C := by
        rw [subsetProj_add_compl, Matrix.mul_one]
      rw [Matrix.mul_add, Matrix.add_mul] at h1; rw [← h1, add_sub_cancel_left]
    let sgn : Fin m → ℝ := fun j => if 0 ≤ jetK W.σ W.h W.k_star (rmsNorm γ z j) then 1 else -1
    let C' : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun j b => sgn j * C j b
    have hC' : ∀ j : Fin m, ∀ b : Fin r, |C' j b| ≤ 1 := fun j b => by
      dsimp [C', sgn]; split_ifs <;> simpa using hC j b
    have hEqF : F_spike = (kernelDual (motherWaveletWeight W) V (rmsNorm γ z))ᵀ * subsetProj S * C' := by
      ext a b
      dsimp [F_spike, M_dual, motherWaveletDual, kernelDual, motherWaveletWeight, C', sgn]
      rw [Matrix.mul_assoc, Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, subsetProj, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      by_cases hj : j ∈ S
      · by_cases h0 : 0 ≤ jetK W.σ W.h W.k_star (rmsNorm γ z j)
        · simp [hj, h0, abs_of_nonneg h0]
        · simp [hj, h0, abs_of_neg (lt_of_not_ge h0)]
      · simp [hj]
    have hBound := (rmsnorm_m2_spike_immune_pairing_bound
      W V C' z S hγ hγ_spike hrms_pos hrms_le hZ_tail hS hC').2
    change frobSq ((kernelDual (motherWaveletWeight W) V (rmsNorm γ z))ᵀ * subsetProj S * C') ≤ _ at hBound
    rw [← hEqF] at hBound
    exact ⟨hDecomp, hBound⟩

/-! ### Unbounded Degree-1 Piecewise-Linear Ramp Witness at Order `k_* = 3` (`φ_tail ≡ 0`) -/

/-- Unbounded unit piecewise-linear ramp `max z 0` (linear on `[0, +∞)`, zero on `(-∞, 0]`). -/
lemma parity_escape_of_active_center (W : OrderKJetMotherWavelet)
    {z_star : ℝ} (hz_star : z_star ∈ W.S_active) (L : ℕ) (hL : 1 ≤ L)
    {ε_goal : ℝ} (hε : 0 < ε_goal) :
    ∃ (d_hid : ℕ) (layers : AffineHiddenStack 2 d_hid) (w_out : Fin d_hid → ℝ) (b_out : ℝ),
      layers.stackDepth = L ∧ parityLogisticRisk (evalM2MLP W.σ layers w_out b_out) < ε_goal := by
  obtain ⟨r, _, hjet⟩ := exists_shifted_twoJet_floor W hz_star
  have hne : jet2 W.σ W.h (z_star + ((r : ℝ) + 1) * W.h) ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hjet
    have hpos : (0 : ℝ) < W.κ_wave / (2 : ℝ) ^ (W.k_star - 2) := div_pos W.hκ_pos (by positivity)
    linarith
  exact parity_escape_of_jet2_ne_zero W hne L hL hε

def unitRamp (z : ℝ) : ℝ := max z 0

/-- `unitRamp` grows without bound on `+∞`, yet its 3-jet is compactly supported! -/
theorem unitRamp_unbounded (M : ℝ) : ∃ z : ℝ, M < unitRamp z :=
  ⟨max M 0 + 1, lt_of_lt_of_le (by linarith [le_max_left M 0]) (le_max_left _ _)⟩

/-- At `z = -1/2` (`h = 1`), `unitRamp` has strictly nonzero 3-jet `|jetK unitRamp 1 3 (-1/2)| = 1/2`. -/
theorem jetK_unitRamp_three_neg_half : |jetK unitRamp 1 3 (-1 / 2)| = 1 / 2 := by
  simp only [jetK, unitRamp]; norm_num

/-- On both tails `|z| ≥ 3` (`z ≥ 3` linear pass-through AND `z ≤ -3` zero flat), `jetK unitRamp 1 3 z = 0`. -/
theorem jetK_unitRamp_three_eq_zero_of_abs_ge_three {z : ℝ} (hz : 3 ≤ |z|) :
    jetK unitRamp 1 3 z = 0 := by
  rcases le_abs.mp hz with hpos | hneg
  · simp only [jetK, unitRamp, max_eq_left (by linarith : (0 : ℝ) ≤ z),
      max_eq_left (by linarith : (0 : ℝ) ≤ z + 1),
      max_eq_left (by linarith : (0 : ℝ) ≤ z + 1 + 1),
      max_eq_left (by linarith : (0 : ℝ) ≤ z + 1 + 1 + 1)]; ring
  · simp only [jetK, unitRamp, max_eq_right (by linarith : z ≤ 0),
      max_eq_right (by linarith : z + 1 ≤ 0),
      max_eq_right (by linarith : z + 1 + 1 ≤ 0),
      max_eq_right (by linarith : z + 1 + 1 + 1 ≤ 0)]; ring

/-- **Non-Vacuity Witness (`unboundedPiecewiseRampOrder3Witness`)**:
`unitRamp z = max z 0` is unbounded as `z → +∞`, yet at `k_star = 3` (`h = 1`, `Z_tail = 3`) it
satisfies `OrderKJetMotherWavelet` with identically zero two-sided tail envelope `φ_tail ≡ 0`! -/
def unboundedPiecewiseRampOrder3Witness : OrderKJetMotherWavelet where
  σ := unitRamp; k_star := 3; hk_ge_two := (by decide); h := 1; hh_pos := zero_lt_one
  L_σ := 1; hL_pos := zero_lt_one; κ_wave := 1 / 2; hκ_pos := (by norm_num)
  Z_tail := 3; hZ_tail_nonneg := (by norm_num); S_active := {-1 / 2}
  hS_active_nonempty := Set.singleton_nonempty (-1 / 2); φ_tail := fun _ => 0
  hφ_nonneg := fun _ => le_rfl; hφ_anti := fun _ _ _ _ => le_rfl
  hσ_mono := fun _ _ huv => max_le_max_right 0 huv
  hσ_lip := fun u v => by
    unfold unitRamp; rw [one_mul, abs_le]
    have hu := le_max_left u 0
    have hu0 := le_max_right u 0
    have hv := le_max_left v 0
    have hv0 := le_max_right v 0
    have h1 := le_abs_self (u - v)
    have h2 := neg_le_abs (u - v)
    rcases max_choice u 0 with hmu | hmu <;> rcases max_choice v 0 with hmv | hmv <;>
      constructor <;> linarith
  hactive_floor := fun z hz => by rw [Set.mem_singleton_iff.mp hz, jetK_unitRamp_three_neg_half]
  htail_localized := fun z hz => by rw [jetK_unitRamp_three_eq_zero_of_abs_ge_three hz, abs_zero]

/-- Exact two-sided (`±∞`) zero spike contamination (`frobSq F_spike = 0`) and arbitrary-depth
(`L ≥ 1`) parity escape for the unbounded ramp witness `unboundedPiecewiseRampOrder3Witness`. -/
theorem unboundedPiecewiseRampOrder3Witness_zero_spike_and_escape {m r : ℕ}
    (V C : Matrix (Fin m) (Fin r) ℝ) (z : Fin m → ℝ) (S : Finset (Fin m))
    {γ γ_spike E_tot : ℝ} (hγ : 0 < γ) (hrms_pos : 0 < rms z) (hrms_le : rms z ≤ Real.sqrt E_tot)
    (hZ : (3 : ℝ) ≤ (γ * γ_spike / Real.sqrt E_tot) * Real.sqrt (m : ℝ))
    (hS : ∀ j ∈ S, γ_spike * Real.sqrt (m : ℝ) ≤ |z j|)
    (hC : ∀ j : Fin m, ∀ b : Fin r, |C j b| ≤ 1) :
    frobSq ((motherWaveletDual unboundedPiecewiseRampOrder3Witness V (rmsNorm γ z))ᵀ * subsetProj S * C) = 0 ∧
      (∀ (L : ℕ), 1 ≤ L → ∀ {ε_goal : ℝ}, 0 < ε_goal →
        ∃ (d_hid : ℕ) (layers : AffineHiddenStack 2 d_hid) (w_out : Fin d_hid → ℝ) (b_out : ℝ),
          layers.stackDepth = L ∧ parityLogisticRisk (evalM2MLP unitRamp layers w_out b_out) < ε_goal) := by
  have hSil := (unboundedPiecewiseRampOrder3Witness.quotient_spike_silencing_and_bulk_gram
    V C z z ∅ S).2.2 hγ hrms_pos hrms_le hZ hS hC
  have hle : frobSq
      ((motherWaveletDual unboundedPiecewiseRampOrder3Witness V (rmsNorm γ z))ᵀ *
        subsetProj S * C) ≤ 0 := by
    simpa [unboundedPiecewiseRampOrder3Witness] using hSil.2
  have hge : 0 ≤ frobSq ((motherWaveletDual unboundedPiecewiseRampOrder3Witness V (rmsNorm γ z))ᵀ * subsetProj S * C) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨le_antisymm hle hge, fun L hL _ hε => by
    obtain ⟨r, _, hfloor⟩ := exists_shifted_twoJet_floor unboundedPiecewiseRampOrder3Witness
      (z_star := -1 / 2) (Set.mem_singleton _)
    have hne : jet2 unboundedPiecewiseRampOrder3Witness.σ unboundedPiecewiseRampOrder3Witness.h
        (-1 / 2 + ((r : ℝ) + 1) * unboundedPiecewiseRampOrder3Witness.h) ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le
        (div_pos unboundedPiecewiseRampOrder3Witness.hκ_pos (by positivity)) hfloor)
    exact parity_escape_of_jet2_ne_zero unboundedPiecewiseRampOrder3Witness hne L hL hε⟩

end
end Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
