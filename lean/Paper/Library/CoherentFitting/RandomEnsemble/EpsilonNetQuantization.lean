module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame
public import Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet

/-!
# BareRandomInit.Core: Integer Grid Quantization & Epsilon-Net Operator Norm
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.RandomEnsemble.SquareOperatorNorm

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet (OrderKJetMotherWavelet symSecant)
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
open Paper.Library.Common.LinearAlgebra (vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le dotProduct_le_vecNorm_mul)
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.CoherentFitting.RandomEnsemble.RandomJetFrame

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Finite Integer-Grid `1/2`-Contraction Operator-Norm Bound (`0` `sSup`) -/

private def truncZero (x : ℝ) : ℤ :=
  if 0 ≤ x then Int.floor x else -Int.floor (-x)

private lemma truncZero_bounds (x : ℝ) :
    |(truncZero x : ℝ)| ≤ |x| ∧ |x - (truncZero x : ℝ)| ≤ 1 := by
  unfold truncZero
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte]
    have hf_nn : (0 : ℝ) ≤ (Int.floor x : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hx
    have hle : (Int.floor x : ℝ) ≤ x := Int.floor_le x
    have hlt : x < (Int.floor x : ℝ) + 1 := Int.lt_floor_add_one x
    rw [abs_of_nonneg hf_nn, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
    exact ⟨hle, by linarith⟩
  · simp only [hx, ↓reduceIte, Int.cast_neg]
    have hnx : 0 ≤ -x := by linarith
    have hf_nn : (0 : ℝ) ≤ (Int.floor (-x) : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hnx
    have hle : (Int.floor (-x) : ℝ) ≤ -x := Int.floor_le (-x)
    have hlt : -x < (Int.floor (-x) : ℝ) + 1 := Int.lt_floor_add_one (-x)
    rw [abs_neg, abs_of_nonneg hf_nn, abs_of_neg (lt_of_not_ge hx),
      show x - -(Int.floor (-x) : ℝ) = -((-x) - (Int.floor (-x) : ℝ)) by ring,
      abs_neg, abs_of_nonneg (by linarith)]
    exact ⟨hle, by linarith⟩

def gridSet (m : ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.Icc (-(4 * (m : ℤ))) (4 * (m : ℤ))).filter
    (fun q => (∑ i : Fin m, |q i|) ≤ 4 * (m : ℤ) ∧ (∑ i : Fin m, (q i) ^ 2) ≤ 16 * (m : ℤ))

def gridVec {m : ℕ} (q : Fin m → ℤ) : Fin m → ℝ :=
  fun i => (q i : ℝ) / (4 * Real.sqrt (m : ℝ))

private lemma grid_quantize_mem_and_err {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ)
    (hu : vecNormSq u ≤ 1) :
    ∃ q ∈ gridSet m, vecNormSq (gridVec q) ≤ 1 ∧ vecNorm (u - gridVec q) ≤ 1 / 4 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  let q : Fin m → ℤ := fun i => truncZero (4 * Real.sqrt (m : ℝ) * u i)
  have hq_abs : ∀ i : Fin m, |(q i : ℝ)| ≤ 4 * Real.sqrt (m : ℝ) * |u i| := fun i => by
    have h1 := (truncZero_bounds (4 * Real.sqrt (m : ℝ) * u i)).1
    rwa [abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.sqrt (m : ℝ))] at h1
  have hq_sq_sum : ∑ i : Fin m, (q i : ℝ) ^ 2 ≤ 16 * (m : ℝ) := by
    calc ∑ i : Fin m, (q i : ℝ) ^ 2 = ∑ i : Fin m, |(q i : ℝ)| ^ 2 :=
            Finset.sum_congr rfl fun _ _ => (sq_abs _).symm
      _ ≤ ∑ i : Fin m, (4 * Real.sqrt (m : ℝ) * |u i|) ^ 2 := Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (abs_nonneg _) (hq_abs i) 2
      _ = 16 * (m : ℝ) * vecNormSq u := by
            unfold vecNormSq; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, sq_abs]; ring
      _ ≤ 16 * (m : ℝ) := mul_le_of_le_one_right (by positivity) hu
  have hq_l1 : ∑ i : Fin m, |(q i : ℝ)| ≤ 4 * (m : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1 : ℝ))
      (fun i => |(q i : ℝ)|)
    simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hsum_nn : 0 ≤ ∑ i : Fin m, |(q i : ℝ)| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have h4m_nn : 0 ≤ 4 * (m : ℝ) := by positivity
    nlinarith
  have hq_mem : q ∈ gridSet m := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_,
      by exact_mod_cast hq_l1, by exact_mod_cast hq_sq_sum⟩
    have hi : |(q i : ℝ)| ≤ 4 * (m : ℝ) :=
      (Finset.single_le_sum (fun k _ => abs_nonneg (q k : ℝ)) (Finset.mem_univ i)).trans hq_l1
    exact abs_le.mp (by exact_mod_cast hi : |q i| ≤ 4 * (m : ℤ))
  have hgv_norm : vecNormSq (gridVec q) ≤ 1 := by
    unfold vecNormSq gridVec
    have hrew : ∑ i : Fin m, ((q i : ℝ) / (4 * Real.sqrt (m : ℝ))) ^ 2 =
        (∑ i : Fin m, (q i : ℝ) ^ 2) / (16 * (m : ℝ)) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_pow, mul_pow, Real.sq_sqrt hm_pos.le]; ring
    rw [hrew, div_le_one (by positivity)]; exact hq_sq_sum
  have herr : vecNorm (u - gridVec q) ≤ 1 / 4 := by
    have hsq : vecNormSq (u - gridVec q) ≤ (1 / 4 : ℝ) ^ 2 := by
      unfold vecNormSq gridVec
      have hpt : ∀ i : Fin m, (u i - (q i : ℝ) / (4 * Real.sqrt (m : ℝ))) ^ 2 ≤
          1 / (16 * (m : ℝ)) := fun i => by
        have hb := (truncZero_bounds (4 * Real.sqrt (m : ℝ) * u i)).2
        have hdiff : u i - (q i : ℝ) / (4 * Real.sqrt (m : ℝ)) =
            (4 * Real.sqrt (m : ℝ) * u i - (q i : ℝ)) / (4 * Real.sqrt (m : ℝ)) := by
          field_simp [hsqrt_pos.ne']
        rw [hdiff, div_pow, mul_pow, Real.sq_sqrt hm_pos.le]
        have hsq1 : (4 * Real.sqrt (m : ℝ) * u i - (q i : ℝ)) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq (by norm_num)
        exact (div_le_div_of_nonneg_right hsq1 (by positivity)).trans_eq (by norm_num)
      calc ∑ i : Fin m, ((u - fun i => (q i : ℝ) / (4 * Real.sqrt (m : ℝ))) i) ^ 2
          ≤ ∑ _i : Fin m, (1 / (16 * (m : ℝ))) := Finset.sum_le_sum fun i _ => hpt i
        _ = (1 / 4 : ℝ) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hm_pos.ne']; ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by norm_num)
  exact ⟨q, hq_mem, hgv_norm, herr⟩

private lemma sum_icc_four_fifths_le_nine :
    ∀ K : ℕ, ∑ z ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((4 / 5 : ℝ)) ^ z.natAbs ≤ 9 := by
  have hgeom : ∀ K : ℕ, ∑ n ∈ Finset.Icc 1 K, ((4 / 5 : ℝ)) ^ n = 4 * (1 - (4 / 5 : ℝ) ^ K) := by
    intro K; induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), ih]; ring
  intro K
  have hsplit : ∑ z ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((4 / 5 : ℝ)) ^ z.natAbs =
      1 + 2 * ∑ n ∈ Finset.Icc 1 K, ((4 / 5 : ℝ)) ^ n := by
    induction K with
    | zero => simp
    | succ K ih =>
      have h1 : Finset.Icc (-((K + 1 : ℕ) : ℤ)) ((K + 1 : ℕ) : ℤ) =
          insert (-((K + 1 : ℕ) : ℤ))
            (insert ((K + 1 : ℕ) : ℤ) (Finset.Icc (-(K : ℤ)) (K : ℤ))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
        Finset.sum_Icc_succ_top (Nat.succ_pos K)]
      have hna1 : (-((K + 1 : ℕ) : ℤ)).natAbs = K + 1 := by omega
      have hna2 : (((K + 1 : ℕ) : ℤ)).natAbs = K + 1 := by omega
      rw [hna1, hna2]; ring
  rw [hsplit, hgeom K]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) K]

lemma gridSet_card_le (m : ℕ) : ((gridSet m).card : ℝ) ≤ (22 : ℝ) ^ m := by
  let Box := Fintype.piFinset fun _ : Fin m => Finset.Icc (-(4 * (m : ℤ))) (4 * (m : ℤ))
  have hpt : ∀ q ∈ gridSet m, (1 : ℝ) ≤ ((5 / 4 : ℝ) ^ (4 * m)) *
      ∏ i : Fin m, ((4 / 5 : ℝ)) ^ (q i).natAbs := fun q hq => by
    have hl1_z : ∑ i : Fin m, |q i| ≤ 4 * (m : ℤ) := (Finset.mem_filter.mp hq).2.1
    have hl1_nat : ∑ i : Fin m, (q i).natAbs ≤ 4 * m := by
      have hz : ((∑ i : Fin m, (q i).natAbs : ℕ) : ℤ) = ∑ i : Fin m, |q i| := by
        push_cast; rfl
      omega
    rw [Finset.prod_pow_eq_pow_sum]
    have hle_pow : ((5 / 4 : ℝ)) ^ (∑ i : Fin m, (q i).natAbs) ≤ (5 / 4 : ℝ) ^ (4 * m) :=
      pow_le_pow_right₀ (by norm_num) hl1_nat
    calc (1 : ℝ) = ((5 / 4 : ℝ) ^ (∑ i : Fin m, (q i).natAbs)) *
            ((4 / 5 : ℝ) ^ (∑ i : Fin m, (q i).natAbs)) := by rw [← mul_pow]; norm_num
      _ ≤ ((5 / 4 : ℝ) ^ (4 * m)) * ((4 / 5 : ℝ) ^ (∑ i : Fin m, (q i).natAbs)) :=
          mul_le_mul_of_nonneg_right hle_pow (pow_nonneg (by norm_num) _)
  calc ((gridSet m).card : ℝ) = ∑ _q ∈ gridSet m, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ gridSet m, (((5 / 4 : ℝ) ^ (4 * m)) *
          ∏ i : Fin m, ((4 / 5 : ℝ)) ^ (q i).natAbs) := Finset.sum_le_sum hpt
    _ ≤ ∑ q ∈ Box, (((5 / 4 : ℝ) ^ (4 * m)) *
          ∏ i : Fin m, ((4 / 5 : ℝ)) ^ (q i).natAbs) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Box) (fun _ _ _ => by positivity)
    _ = ((5 / 4 : ℝ) ^ (4 * m)) *
          ∏ _i : Fin m, (∑ z ∈ Finset.Icc (-(4 * (m : ℤ))) (4 * (m : ℤ)), ((4 / 5 : ℝ)) ^ z.natAbs) := by
        rw [← Finset.mul_sum]; congr 1
        exact (Finset.prod_univ_sum
          (t := fun _ : Fin m => Finset.Icc (-(4 * (m : ℤ))) (4 * (m : ℤ)))
          (f := fun _ z => ((4 / 5 : ℝ)) ^ z.natAbs)).symm
    _ ≤ ((5 / 4 : ℝ) ^ (4 * m)) * (9 : ℝ) ^ m := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [show (9 : ℝ) ^ m = ∏ _i : Fin m, (9 : ℝ) by simp]
        exact Finset.prod_le_prod₀
          (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (by norm_num) _)
          (fun _ _ => sum_icc_four_fifths_le_nine (4 * m))
    _ = (((5 / 4 : ℝ) ^ 4) * 9) ^ m := by rw [pow_mul, ← mul_pow]
    _ ≤ (22 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by norm_num) m

lemma opNorm_of_grid_bound {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℝ)
    {M : ℝ} (_hM : 0 ≤ M)
    (hgrid : ∀ p ∈ gridSet m, ∀ q ∈ gridSet m, |(gridVec p) ⬝ᵥ (A *ᵥ gridVec q)| ≤ M) :
    (∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ (2 * M + Real.sqrt (frobSq A) / (2 : ℝ) ^ m) * vecNorm u) ∧
      (∀ v : Fin m → ℝ, vecNorm (Aᵀ *ᵥ v) ≤ (2 * M + Real.sqrt (frobSq A) / (2 : ℝ) ^ m) * vecNorm v) := by
  have dual_of_primal : ∀ {B : ℝ}, 0 ≤ B → (∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ B * vecNorm u) →
      ∀ v : Fin m → ℝ, vecNorm (Aᵀ *ᵥ v) ≤ B * vecNorm v := fun {B} _ hB v => by
    by_cases hv0 : vecNorm (Aᵀ *ᵥ v) = 0
    · rw [hv0]; exact mul_nonneg (by linarith [vecNorm_nonneg (A *ᵥ (0 : Fin m → ℝ)), hB 0]) (vecNorm_nonneg v)
    · have hpos : 0 < vecNorm (Aᵀ *ᵥ v) := lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hv0)
      have hdot : vecNormSq (Aᵀ *ᵥ v) = v ⬝ᵥ (A *ᵥ (Aᵀ *ᵥ v)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        simp [vecNormSq, dotProduct, sq]
      have hle : vecNorm (Aᵀ *ᵥ v) ^ 2 ≤ (B * vecNorm v) * vecNorm (Aᵀ *ᵥ v) := by
        rw [sq_vecNorm, hdot]; refine (dotProduct_le_vecNorm_mul v _).trans ?_
        linarith [mul_le_mul_of_nonneg_left (hB (Aᵀ *ᵥ v)) (vecNorm_nonneg v)]
      exact le_of_mul_le_mul_right (by simpa [sq] using hle) hpos
  have hfrob : ∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ Real.sqrt (frobSq A) * vecNorm u := fun u => by
    have hsq : vecNormSq (A *ᵥ u) ≤ frobSq A * vecNormSq u := by
      unfold vecNormSq frobSq; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa [Matrix.mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) u
    have hnn : 0 ≤ frobSq A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul hnn, ← sq_vecNorm u, Real.sqrt_sq (vecNorm_nonneg u)] at hrt
  have hstep : ∀ {B : ℝ}, 0 ≤ B → (∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ B * vecNorm u) →
      ∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ (M + B / 2) * vecNorm u := fun {B} hB hBu u => by
    by_cases hu0 : vecNorm u = 0
    · have hu_eq : u = 0 := by
        ext i; have h0 : vecNormSq u = 0 := by rw [← sq_vecNorm, hu0, zero_pow (by decide)]
        exact sq_eq_zero_iff.mp (le_antisymm
          ((Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i)).trans_eq h0) (sq_nonneg _))
      subst hu_eq; simp [Matrix.mulVec_zero, vecNorm, vecNormSq]
    · have hu_pos : 0 < vecNorm u := lt_of_le_of_ne (vecNorm_nonneg u) (Ne.symm hu0)
      by_cases hAu0 : vecNorm (A *ᵥ u) = 0
      · rw [hAu0]; positivity
      · have _hAu_pos : 0 < vecNorm (A *ᵥ u) := lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hAu0)
        let u₁ : Fin m → ℝ := (1 / vecNorm u) • u
        let v₁ : Fin m → ℝ := (1 / vecNorm (A *ᵥ u₁)) • (A *ᵥ u₁)
        have hAu1_eq : A *ᵥ u₁ = (1 / vecNorm u) • (A *ᵥ u) := Matrix.mulVec_smul A _ u
        have hAu1_pos : 0 < vecNorm (A *ᵥ u₁) := by
          rw [hAu1_eq, vecNorm_smul, abs_of_pos (one_div_pos.mpr hu_pos)]; positivity
        have hu1_norm : vecNormSq u₁ ≤ 1 := by
          rw [← sq_vecNorm, vecNorm_smul, abs_of_pos (one_div_pos.mpr hu_pos),
            one_div_mul_cancel hu_pos.ne', one_pow]
        have hv1_norm_eq : vecNorm v₁ = 1 := by
          dsimp [v₁]; rw [vecNorm_smul, abs_of_pos (one_div_pos.mpr hAu1_pos),
            one_div_mul_cancel hAu1_pos.ne']
        have hv1_norm : vecNormSq v₁ ≤ 1 := by rw [← sq_vecNorm, hv1_norm_eq, one_pow]
        obtain ⟨q, hq_mem, hq_norm, hq_err⟩ := grid_quantize_mem_and_err hm u₁ hu1_norm
        obtain ⟨p, hp_mem, _, hp_err⟩ := grid_quantize_mem_and_err hm v₁ hv1_norm
        have hq_vn : vecNorm (gridVec q) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq_norm
        have hid : vecNorm (A *ᵥ u₁) = v₁ ⬝ᵥ (A *ᵥ u₁) := by
          dsimp [v₁]; rw [smul_dotProduct, smul_eq_mul,
            show (A *ᵥ u₁) ⬝ᵥ (A *ᵥ u₁) = vecNorm (A *ᵥ u₁) ^ 2 by
              rw [sq_vecNorm]; simp [vecNormSq, dotProduct, sq]]
          field_simp [hAu1_pos.ne']
        have hsplit : v₁ ⬝ᵥ (A *ᵥ u₁) = (gridVec p) ⬝ᵥ (A *ᵥ gridVec q) +
            (v₁ - gridVec p) ⬝ᵥ (A *ᵥ gridVec q) + (Aᵀ *ᵥ v₁) ⬝ᵥ (u₁ - gridVec q) := by
          have hadj : v₁ ⬝ᵥ (A *ᵥ (u₁ - gridVec q)) = (Aᵀ *ᵥ v₁) ⬝ᵥ (u₁ - gridVec q) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          have hlin : v₁ ⬝ᵥ (A *ᵥ u₁) - (gridVec p) ⬝ᵥ (A *ᵥ gridVec q) -
              (v₁ - gridVec p) ⬝ᵥ (A *ᵥ gridVec q) = v₁ ⬝ᵥ (A *ᵥ (u₁ - gridVec q)) := by
            rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]; ring
          linarith
        have ht1 : (gridVec p) ⬝ᵥ (A *ᵥ gridVec q) ≤ M :=
          (le_abs_self _).trans (hgrid p hp_mem q hq_mem)
        have ht2 : (v₁ - gridVec p) ⬝ᵥ (A *ᵥ gridVec q) ≤ B / 4 := by
          refine (dotProduct_le_vecNorm_mul _ _).trans ?_
          have hAq : vecNorm (A *ᵥ gridVec q) ≤ B :=
            (hBu (gridVec q)).trans (mul_le_of_le_one_right hB hq_vn)
          nlinarith [vecNorm_nonneg (v₁ - gridVec p), vecNorm_nonneg (A *ᵥ gridVec q)]
        have ht3 : (Aᵀ *ᵥ v₁) ⬝ᵥ (u₁ - gridVec q) ≤ B / 4 := by
          refine (dotProduct_le_vecNorm_mul _ _).trans ?_
          have hAv : vecNorm (Aᵀ *ᵥ v₁) ≤ B := by
            have := dual_of_primal hB hBu v₁; rwa [hv1_norm_eq, mul_one] at this
          nlinarith [vecNorm_nonneg (Aᵀ *ᵥ v₁), vecNorm_nonneg (u₁ - gridVec q)]
        have hu1_ub : vecNorm (A *ᵥ u₁) ≤ M + B / 2 := by linarith
        rw [hAu1_eq, vecNorm_smul, abs_of_pos (one_div_pos.mpr hu_pos), one_div_mul_eq_div] at hu1_ub
        exact (div_le_iff₀ hu_pos).mp hu1_ub
  let Bseq : ℕ → ℝ := fun k => 2 * M * (1 - 1 / (2 : ℝ) ^ k) + Real.sqrt (frobSq A) / (2 : ℝ) ^ k
  have hB_ind : ∀ k : ℕ, 0 ≤ Bseq k ∧ ∀ u : Fin m → ℝ, vecNorm (A *ᵥ u) ≤ Bseq k * vecNorm u := by
    intro k; induction k with
    | zero => refine ⟨by dsimp [Bseq]; simp [Real.sqrt_nonneg], fun u => by simpa [Bseq] using hfrob u⟩
    | succ k ih =>
      have hrec : Bseq (k + 1) = M + Bseq k / 2 := by dsimp [Bseq]; rw [pow_succ]; ring
      rw [hrec]; exact ⟨by linarith [ih.1], hstep ih.1 ih.2⟩
  have hle_B : Bseq m ≤ 2 * M + Real.sqrt (frobSq A) / (2 : ℝ) ^ m := by
    dsimp [Bseq]; linarith [show 0 ≤ 2 * M * (1 / (2 : ℝ) ^ m) by positivity]
  have hprimal : ∀ u : Fin m → ℝ,
      vecNorm (A *ᵥ u) ≤ (2 * M + Real.sqrt (frobSq A) / (2 : ℝ) ^ m) * vecNorm u := fun u =>
    ((hB_ind m).2 u).trans (mul_le_mul_of_nonneg_right hle_B (vecNorm_nonneg u))
  exact ⟨hprimal, dual_of_primal (by positivity) hprimal⟩

end
end Paper.Library.CoherentFitting.RandomEnsemble.SquareOperatorNorm
