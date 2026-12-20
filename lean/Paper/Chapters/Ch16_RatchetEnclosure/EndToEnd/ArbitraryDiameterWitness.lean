module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Definition.TrainingAxioms.T1_DataLaplacian
public import Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
public import Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BalancedScaleRegime

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.ArbitraryDiameterWitness`

Arbitrary `N = K * C`, arbitrary transverse diameter `D_perp > 0` simultaneous Chapter 15 +
Chapter 16 non-vacuity witness (`general_nc_arbitrary_diameter_witness`).
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Definition.TrainingAxioms.T1_DataLaplacian
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel
  (BareMLPParam bareMLPCESGDTraj bareMLPCESGDTraj_Wout_common_mode_conserved)
open Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCDataLaplacianWiring
  (valleyFinset valleyCard valleyAvg valleyAvgProj globalAvg sum_comp_valley_eq
    exists_valley_contrast_basis)
open Paper.Library.CoherentFitting.RatchetEnclosure.StoppedPredictorPopulationRisk
  (pushCellDist InGoodCellCoverage)

noncomputable section
set_option autoImplicit false

/-! ## Section 6 — Arbitrary `N = K * C`, Arbitrary Diameter `D_perp > 0` Witness & End-to-End Closure -/

private def valleyIndexEquiv (K C : ℕ) (hC : 0 < C) : Fin K × Fin C ≃ Fin (K * C) where
  toFun p := ⟨p.1.val * C + p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    nlinarith⟩
  invFun s := (⟨s.val / C, Nat.div_lt_of_lt_mul (by
    have hs := s.isLt
    linarith [mul_comm K C])⟩, ⟨s.val % C, Nat.mod_lt s.val hC⟩)
  left_inv p := by
    ext
    · change (p.1.val * C + p.2.val) / C = p.1.val
      rw [Nat.mul_comm p.1.val C, Nat.mul_add_div hC, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · change (p.1.val * C + p.2.val) % C = p.2.val
      rw [Nat.mul_comm p.1.val C, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv s := by
    ext
    change s.val / C * C + s.val % C = s.val
    rw [Nat.mul_comm (s.val / C) C]
    exact Nat.div_add_mod s.val C

/-- **Arbitrary `N = K * C`, Arbitrary Transverse Diameter `D_perp > 0` Non-Vacuity Witness
(`general_nc_arbitrary_diameter_witness`)**:
For ANY `W : OrderKJetMotherWavelet`, ANY `C ≥ 2`, ANY `K ≥ 1` (`N = K * C`), and ANY
arbitrary transverse diameter `D_perp > 0`, constructs `x_{c,j} = (e_c, ξ_{c,j}) ∈ ℝ^{C + K}`
with `∑_j ξ_{c,j} = 0`, `‖ξ_{c,j}‖ = D_perp` (for `K ≥ 2`), `L^2(μ)` moment `≤ 1 + D_perp^2`,
intrinsic Data-Laplacian contrast basis (`exists_valley_contrast_basis`) with `μ_act = 1/C` and
`δ_0 = 0`, Law 1 scale regime (`0 < σ_1`, `c_trans = 1/2`), Law 4 exact `W_outᵀ *ᵥ 1_C`
conservation, and simultaneous Ch. 16 population cell preconditions! -/
theorem general_nc_arbitrary_diameter_witness
    (W : OrderKJetMotherWavelet) {C K : ℕ} (hC : 2 ≤ C) (hK : 1 ≤ K) {D_perp : ℝ} (hD : 0 < D_perp) :
    let N : ℕ := K * C
    let y : Fin N → Fin C := fun s => ⟨s.val % C, Nat.mod_lt s.val (by omega)⟩
    let j_of : Fin N → Fin K := fun s =>
      ⟨s.val / C, Nat.div_lt_of_lt_mul (by
        have hs := s.isLt
        dsimp [N] at hs
        linarith [mul_comm K C])⟩
    let ξ : Fin C → Fin K → Fin K → ℝ := fun _ j i =>
      if 2 ≤ K then (D_perp / Real.sqrt (((K : ℝ) - 1) / (K : ℝ))) * ((if i = j then (1 : ℝ) else 0) - 1 / (K : ℝ))
      else 0
    let X : Fin N → Fin (C + K) → ℝ := fun s idx =>
      if h : idx.val < C then (if y s = ⟨idx.val, h⟩ then (1 : ℝ) else 0)
      else ξ (y s) (j_of s) ⟨idx.val - C, by omega⟩
    let H_0_c : Matrix (Fin N) (Fin C) ℝ := Matrix.of fun s c =>
      (if y s = c then (1 : ℝ) else 0) - 1 / (C : ℝ)
    -- (1) Exact balanced valley cardinalities `valleyCard y c = K`, `π_min = 1 / C`
    (∀ c : Fin C, valleyCard y c = K ∧ (1 / (C : ℝ)) * (N : ℝ) ≤ (valleyCard y c : ℝ)) ∧
    -- (2) Transverse zero-mean `∑_j ξ_{c,j} = 0` and exact arbitrary diameter `‖ξ_{c,j}‖ = D_perp` (`K ≥ 2`)
    (∀ c : Fin C, ∀ i : Fin K, ∑ j : Fin K, ξ c j i = 0) ∧
    (2 ≤ K → ∀ c : Fin C, ∀ j : Fin K, vecNorm (ξ c j) = D_perp) ∧
    -- (3) Exact `L^2(μ)` second moment `≤ 1 + D_perp^2`
    ((1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ 1 + D_perp ^ 2) ∧
    -- (4) Intrinsic Data-Laplacian contrast basis (`μ_act = 1 / C`, `δ_0 = 0`)
    (∃ U_μ : Matrix (Fin N) (Fin (C - 1)) ℝ,
      (1 / (N : ℝ)) • (U_μᵀ * U_μ) = 1 ∧
      (∀ a : Fin (C - 1), ∑ s : Fin N, U_μ s a = 0) ∧
      (let U : Matrix (Fin N) (Fin (C - 1)) ℝ := (1 / Real.sqrt (N : ℝ)) • U_μ
       Uᵀ * U = 1 ∧
       (∀ v : Fin (C - 1) → ℝ,
         (1 / (C : ℝ)) * (v ⬝ᵥ v) ≤ ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_0_c))ᵀ *ᵥ v) ⬝ᵥ
           ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_0_c))ᵀ *ᵥ v)) ∧
       (∀ Z : Matrix (Fin N) (Fin C) ℝ,
         frobSq ((((1 / Real.sqrt (N : ℝ)) • H_0_c) -
           U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_0_c)))ᵀ * Z) ≤ 0 ^ 2 * frobSq Z))) ∧
    -- (5) Law 1 scale regime (`0 < σ_1`, `c_trans = 1/2`)
    (∃ reg : BalancedRatchetScaleRegime W,
      reg.R_X = Real.sqrt (1 + D_perp ^ 2) ∧ 0 < reg.σ_1 ∧ W.L_σ * (4 * reg.σ_hid) = 1 / 2) ∧
    -- (6) Law 4 exact `W_outᵀ *ᵥ 1_C` conservation
    (∀ (k m : ℕ) (η₁ η_b1 : ℝ) (η_hid η_bhid : Fin (k + 1) → ℝ) (η_out η_bout : ℝ)
      (θ_0 : BareMLPParam k m (C + K) C) (t : ℕ),
      ((bareMLPCESGDTraj W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ_0 t).W_out)ᵀ *ᵥ (fun _ => 1) =
        θ_0.W_outᵀ *ᵥ (fun _ => 1)) ∧
    -- (7) Ch. 16 population cell preconditions (`InGoodCellCoverage`, `κ_pop = 1`, `lam_pop = 1`)
    (let π_cell : Fin 2 → ℝ := fun _ => 1 / 2
     let K_cell : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
     InGoodCellCoverage π_cell π_cell ∧
     (∀ b : Fin 2, (1 : ℝ) ≤ ∑ a : Fin 2, π_cell a * K_cell a b) ∧
     (∀ g : Fin 2 → Fin C → ℝ,
       let g_mean : Fin C → ℝ := fun c => ∑ a : Fin 2, π_cell a * g a c
       (1 : ℝ) * (∑ a : Fin 2, π_cell a * vecSq (fun c => g a c - g_mean c)) ≤
         kernelSelfDirichlet K_cell π_cell g)) := by
  intro N y j_of ξ X H_0_c
  have hC_pos : 0 < C := by omega
  have hK_pos : 0 < K := by omega
  have hN2 : 2 ≤ N := by dsimp [N]; nlinarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hC_rpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
  have hK_rpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  let e := valleyIndexEquiv K C hC_pos
  -- (1) Valley cardinality `valleyCard y c = K`
  have hCard : ∀ c : Fin C, valleyCard y c = K := fun c => by
    unfold valleyCard valleyFinset
    have hbij : Finset.univ.filter (fun s : Fin N => y s = c) =
        (Finset.univ : Finset (Fin K)).image (fun j : Fin K => e (j, c)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hys
        refine ⟨j_of s, ?_⟩
        have hpair : (j_of s, c) = e.symm s := by
          ext
          · rfl
          · exact congrArg Fin.val hys.symm
        rw [hpair, Equiv.apply_symm_apply]
      · rintro ⟨j, rfl⟩
        have hinv := e.symm_apply_apply (j, c)
        exact congrArg Prod.snd hinv
    rw [hbij, Finset.card_image_of_injective _ fun j₁ j₂ h => congrArg Prod.fst (e.injective h),
      Finset.card_univ, Fintype.card_fin]
  have hPart1 : ∀ c : Fin C, valleyCard y c = K ∧ (1 / (C : ℝ)) * (N : ℝ) ≤ (valleyCard y c : ℝ) := fun c => by
    refine ⟨hCard c, ?_⟩
    rw [hCard c]
    dsimp [N]
    push_cast
    field_simp [hC_rpos.ne']
    exact le_rfl
  -- (2) Transverse zero mean and exact norm `D_perp` for `2 ≤ K`
  have hMean_ξ : ∀ c : Fin C, ∀ i : Fin K, ∑ j : Fin K, ξ c j i = 0 := fun c i => by
    dsimp [ξ]
    by_cases hK2 : 2 ≤ K
    · simp only [hK2, ↓reduceIte, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [mul_one_div_cancel hK_rpos.ne', sub_self, mul_zero]
    · simp [hK2]
  have hNormSq_ξ : 2 ≤ K → ∀ c : Fin C, ∀ j : Fin K, vecNormSq (ξ c j) = D_perp ^ 2 := fun hK2 c j => by
    have hK2r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    have hrat_pos : (0 : ℝ) < ((K : ℝ) - 1) / (K : ℝ) := div_pos (by linarith) hK_rpos
    unfold vecNormSq
    dsimp [ξ]
    simp only [hK2, ↓reduceIte, mul_pow, ← Finset.mul_sum]
    have hsum_u : ∑ i : Fin K, ((if i = j then (1 : ℝ) else 0) - 1 / (K : ℝ)) ^ 2 =
        ((K : ℝ) - 1) / (K : ℝ) := by
      have hexp : ∀ i : Fin K, ((if i = j then (1 : ℝ) else 0) - 1 / (K : ℝ)) ^ 2 =
          (if i = j then (1 : ℝ) - 2 / (K : ℝ) else 0) + (1 / (K : ℝ)) ^ 2 := fun i => by
        by_cases h : i = j
        · simp [h]; ring
        · simp [h]
      simp_rw [hexp]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hK_rpos.ne']
      ring
    have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
    rw [hsum_u, div_pow, Real.sq_sqrt hrat_pos.le]
    field_simp [hrat_pos.ne', hK1, hK_rpos.ne']
  have hNorm_ξ : 2 ≤ K → ∀ c : Fin C, ∀ j : Fin K, vecNorm (ξ c j) = D_perp := fun hK2 c j => by
    unfold vecNorm
    rw [hNormSq_ξ hK2 c j, Real.sqrt_sq hD.le]
  -- (3) `L^2(μ)` second moment bound
  have hPt_sq : ∀ s : Fin N, vecNormSq (X s) ≤ 1 + D_perp ^ 2 := fun s => by
    unfold vecNormSq
    rw [Fin.sum_univ_add]
    have h1 : ∑ i : Fin C, (X s (Fin.castAdd K i)) ^ 2 = 1 := by
      have hpt : ∀ i : Fin C, (X s (Fin.castAdd K i)) ^ 2 = if y s = i then (1 : ℝ) else 0 := fun i => by
        dsimp [X]
        have hlt : i.val < C := i.isLt
        simp only [hlt, ↓reduceDIte]
        by_cases h : y s = i
        · simp [h]
        · simp [h]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h2 : ∑ i : Fin K, (X s (Fin.natAdd C i)) ^ 2 = vecNormSq (ξ (y s) (j_of s)) := by
      unfold vecNormSq
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [X]
      have hnot : ¬ (C + i.val < C) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [h1, h2]
    by_cases hK2 : 2 ≤ K
    · rw [hNormSq_ξ hK2 (y s) (j_of s)]
    · have hξ0 : vecNormSq (ξ (y s) (j_of s)) = 0 := by
        unfold vecNormSq
        simp [ξ, hK2]
      rw [hξ0]
      nlinarith [sq_nonneg D_perp]
  have hMom2_X : (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s) ≤ 1 + D_perp ^ 2 := by
    calc (1 / (N : ℝ)) * ∑ s : Fin N, vecNormSq (X s)
        ≤ (1 / (N : ℝ)) * ∑ _s : Fin N, (1 + D_perp ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hPt_sq s) (by positivity)
      _ = 1 + D_perp ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  -- (4) Intrinsic Data-Laplacian basis + coercivity `μ_act = 1/C`, `δ_0 = 0`
  obtain ⟨U_μ, hUμ_orth, hUμ_zero, hUμ_comp⟩ :=
    exists_valley_contrast_basis hN2 hC y (fun c => by rw [hCard c]; exact hK)
  have hPart4 : ∃ U_μ : Matrix (Fin N) (Fin (C - 1)) ℝ,
      (1 / (N : ℝ)) • (U_μᵀ * U_μ) = 1 ∧
      (∀ a : Fin (C - 1), ∑ s : Fin N, U_μ s a = 0) ∧
      (let U : Matrix (Fin N) (Fin (C - 1)) ℝ := (1 / Real.sqrt (N : ℝ)) • U_μ
       Uᵀ * U = 1 ∧
       (∀ v : Fin (C - 1) → ℝ,
         (1 / (C : ℝ)) * (v ⬝ᵥ v) ≤ ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_0_c))ᵀ *ᵥ v) ⬝ᵥ
           ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_0_c))ᵀ *ᵥ v)) ∧
       (∀ Z : Matrix (Fin N) (Fin C) ℝ,
         frobSq ((((1 / Real.sqrt (N : ℝ)) • H_0_c) -
           U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_0_c)))ᵀ * Z) ≤ 0 ^ 2 * frobSq Z)) := by
    refine ⟨U_μ, hUμ_orth, hUμ_zero, ?_⟩
    intro U
    have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hU_orth : Uᵀ * U = 1 := by
      dsimp [U]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsc : (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) = 1 / (N : ℝ) := by
        rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hN_pos.le]
      rw [hsc]
      exact hUμ_orth
    have hH_in_span : H_0_c = U * (Uᵀ * H_0_c) := by
      ext s c
      have hval : valleyAvgProj y (fun s' => H_0_c s' c) s = H_0_c s c := by
        unfold valleyAvgProj valleyAvg H_0_c
        simp only [Matrix.of_apply]
        have hcon : ∑ s' ∈ valleyFinset y (y s), ((if y s' = c then (1 : ℝ) else 0) - 1 / (C : ℝ)) =
            (valleyCard y (y s) : ℝ) * ((if y s = c then (1 : ℝ) else 0) - 1 / (C : ℝ)) := by
          have h1 : ∑ s' ∈ valleyFinset y (y s), ((if y s' = c then (1 : ℝ) else 0) - 1 / (C : ℝ)) =
              ∑ _s' ∈ valleyFinset y (y s), ((if y s = c then (1 : ℝ) else 0) - 1 / (C : ℝ)) :=
            Finset.sum_congr rfl fun s' hs' => by rw [(Finset.mem_filter.mp hs').2]
          rw [h1, Finset.sum_const, nsmul_eq_mul]
          rfl
        rw [hcon]
        have hNc_ne : (valleyCard y (y s) : ℝ) ≠ 0 := by rw [hCard]; exact hK_rpos.ne'
        field_simp [hNc_ne]
      have hglob : globalAvg (fun s' => H_0_c s' c) = 0 := by
        unfold globalAvg H_0_c
        simp only [Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hind : ∑ s' : Fin N, (if y s' = c then (1 : ℝ) else 0) = (K : ℝ) := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hCard c
        rw [hind]
        dsimp [N]
        push_cast
        field_simp [hC_rpos.ne', hK_rpos.ne']
        ring
      have hcomp := hUμ_comp (fun s' => H_0_c s' c) s
      rw [hval, hglob, zero_add] at hcomp
      rw [hcomp]
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsc : (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) = 1 / (N : ℝ) := by
        rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hN_pos.le]
      have hrew : ∑ s' : Fin N, (1 / Real.sqrt (N : ℝ)) * U_μ s' a * H_0_c s' c =
          (1 / Real.sqrt (N : ℝ)) * ∑ s' : Fin N, U_μ s' a * H_0_c s' c := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew, ← hsc]
      ring
    have hLeak_zero : ∀ Z : Matrix (Fin N) (Fin C) ℝ,
        frobSq ((((1 / Real.sqrt (N : ℝ)) • H_0_c) -
          U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_0_c)))ᵀ * Z) ≤ 0 ^ 2 * frobSq Z := fun Z => by
      have hz : ((1 / Real.sqrt (N : ℝ)) • H_0_c) - U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_0_c)) = 0 := by
        rw [Matrix.mul_smul, Matrix.mul_smul, ← smul_sub, ← hH_in_span, sub_self, smul_zero]
      rw [hz, Matrix.transpose_zero, Matrix.zero_mul]
      simp [frobSq]
    have hCoerc_1C : ∀ v : Fin (C - 1) → ℝ,
        (1 / (C : ℝ)) * (v ⬝ᵥ v) ≤ ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_0_c))ᵀ *ᵥ v) ⬝ᵥ
          ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_0_c))ᵀ *ᵥ v) := by
      intro v
      set w : Fin N → ℝ := U *ᵥ v
      have hw_norm : w ⬝ᵥ w = v ⬝ᵥ v := by
        dsimp [w]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU_orth, Matrix.one_mulVec]
      have hw_sum : ∑ s : Fin N, w s = 0 := by
        dsimp [w, U]
        simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hpull : ∑ s : Fin N, (1 / Real.sqrt (N : ℝ)) * U_μ s a * v a =
            ((1 / Real.sqrt (N : ℝ)) * v a) * ∑ s : Fin N, U_μ s a := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hpull, hUμ_zero a, mul_zero]
      have hw_val : ∀ s : Fin N, valleyAvgProj y w s = w s := fun s => by
        have hcomp := hUμ_comp w s
        have hgw : globalAvg w = 0 := by
          unfold globalAvg
          rw [hw_sum, mul_zero]
        rw [hgw, zero_add] at hcomp
        rw [hcomp]
        have hcoef : ∀ a : Fin (C - 1), (1 / (N : ℝ)) * ∑ s' : Fin N, U_μ s' a * w s' =
            (1 / Real.sqrt (N : ℝ)) * v a := fun a => by
          have h1 : (Uᵀ *ᵥ w) a = v a := by
            dsimp [w]
            rw [Matrix.mulVec_mulVec, hU_orth, Matrix.one_mulVec]
          rw [← h1]
          simp only [U, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
          have hsc : (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) = 1 / (N : ℝ) := by
            rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hN_pos.le]
          have hpull : ∑ i : Fin N, (1 / Real.sqrt (N : ℝ)) * U_μ i a * w i =
              (1 / Real.sqrt (N : ℝ)) * ∑ i : Fin N, U_μ i a * w i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull, ← mul_assoc, hsc]
        have hwu : w s = ∑ a : Fin (C - 1), (1 / Real.sqrt (N : ℝ)) * U_μ s a * v a := by
          dsimp [w, U]
          simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
        rw [hwu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, hcoef a]
        ring
      have hvec_eq : (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_0_c))ᵀ *ᵥ v =
          ((1 / Real.sqrt (N : ℝ)) • H_0_c)ᵀ *ᵥ w := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
      rw [hvec_eq]
      have hcoord : ∀ c : Fin C, (((1 / Real.sqrt (N : ℝ)) • H_0_c)ᵀ *ᵥ w) c =
          ((K : ℝ) / Real.sqrt (N : ℝ)) * valleyAvg y w c := fun c => by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply,
          H_0_c, Matrix.of_apply, smul_eq_mul]
        have hrew : ∑ s : Fin N, (1 / Real.sqrt (N : ℝ)) * ((if y s = c then (1 : ℝ) else 0) - 1 / (C : ℝ)) * w s =
            (1 / Real.sqrt (N : ℝ)) * (∑ s : Fin N, (if y s = c then w s else 0) - (1 / (C : ℝ)) * ∑ s : Fin N, w s) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases h : y s = c <;> simp [h] <;> ring
        rw [hrew, hw_sum, mul_zero, sub_zero, ← Finset.sum_filter]
        change (1 / Real.sqrt (N : ℝ)) * ∑ s ∈ valleyFinset y c, w s = _
        unfold valleyAvg
        rw [hCard c]
        field_simp [hsqN, hK_rpos.ne']
      have hdot_eq : (((1 / Real.sqrt (N : ℝ)) • H_0_c)ᵀ *ᵥ w) ⬝ᵥ (((1 / Real.sqrt (N : ℝ)) • H_0_c)ᵀ *ᵥ w) =
          (1 / (C : ℝ)) * (w ⬝ᵥ w) := by
        unfold dotProduct
        simp_rw [hcoord]
        have hsum_w : ∑ s : Fin N, w s * w s = ∑ c : Fin C, (K : ℝ) * (valleyAvg y w c * valleyAvg y w c) := by
          have hpt : ∀ s : Fin N, w s * w s = valleyAvg y w (y s) * valleyAvg y w (y s) := fun s => by
            rw [← hw_val s]
            rfl
          simp_rw [hpt, sum_comp_valley_eq y (fun c => valleyAvg y w c * valleyAvg y w c)]
          refine Finset.sum_congr rfl fun c _ => by rw [hCard c]
        rw [hsum_w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hN_eq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (K : ℝ) * (C : ℝ) := by
          rw [Real.mul_self_sqrt hN_pos.le]
          dsimp [N]
          push_cast
          rfl
        have hK_sq : ((K : ℝ) / Real.sqrt (N : ℝ)) * ((K : ℝ) / Real.sqrt (N : ℝ)) = (K : ℝ) / (C : ℝ) := by
          rw [div_mul_div_comm, hN_eq]
          field_simp [hK_rpos.ne', hC_rpos.ne']
        have halg : ((K : ℝ) / Real.sqrt (N : ℝ)) * valleyAvg y w c *
              (((K : ℝ) / Real.sqrt (N : ℝ)) * valleyAvg y w c) =
            (((K : ℝ) / Real.sqrt (N : ℝ)) * ((K : ℝ) / Real.sqrt (N : ℝ))) *
              (valleyAvg y w c * valleyAvg y w c) := by ring
        rw [halg, hK_sq]
        ring
      rw [hdot_eq, hw_norm]
    exact ⟨hU_orth, hCoerc_1C, hLeak_zero⟩
  -- (5) Law 1 witness
  have hRX_pos : 0 < Real.sqrt (1 + D_perp ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hLaw1_spec := witnessBalancedRatchetScaleRegime_spec W hRX_pos
  have hPart5 : ∃ reg : BalancedRatchetScaleRegime W,
      reg.R_X = Real.sqrt (1 + D_perp ^ 2) ∧ 0 < reg.σ_1 ∧ W.L_σ * (4 * reg.σ_hid) = 1 / 2 :=
    ⟨witnessBalancedRatchetScaleRegime W hRX_pos, rfl, hLaw1_spec.1, hLaw1_spec.2.2.2.1⟩
  -- (6) Law 4 conservation
  have hPart6 : ∀ (k m : ℕ) (η₁ η_b1 : ℝ) (η_hid η_bhid : Fin (k + 1) → ℝ) (η_out η_bout : ℝ)
      (θ_0 : BareMLPParam k m (C + K) C) (t : ℕ),
      ((bareMLPCESGDTraj W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ_0 t).W_out)ᵀ *ᵥ (fun _ => 1) =
        θ_0.W_outᵀ *ᵥ (fun _ => 1) :=
    fun k m η₁ η_b1 η_hid η_bhid η_out η_bout θ_0 t =>
      (bareMLPCESGDTraj_Wout_common_mode_conserved W X y η₁ η_b1 η_hid η_bhid η_out η_bout θ_0 t).1
  -- (7) Ch. 16 population cell preconditions on `Fin 2`
  have hPart7 :
      let π_cell : Fin 2 → ℝ := fun _ => 1 / 2
      let K_cell : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
      InGoodCellCoverage π_cell π_cell ∧
      (∀ b : Fin 2, (1 : ℝ) ≤ ∑ a : Fin 2, π_cell a * K_cell a b) ∧
      (∀ g : Fin 2 → Fin C → ℝ,
        let g_mean : Fin C → ℝ := fun c => ∑ a : Fin 2, π_cell a * g a c
        (1 : ℝ) * (∑ a : Fin 2, π_cell a * vecSq (fun c => g a c - g_mean c)) ≤
          kernelSelfDirichlet K_cell π_cell g) := by
    intro π_cell K_cell
    refine ⟨fun _ => by norm_num [π_cell], fun _ => by norm_num [π_cell, K_cell, Fin.sum_univ_two], fun g => ?_⟩
    intro g_mean
    unfold kernelSelfDirichlet kernelCrossDirichlet vecSq
    simp only [π_cell, K_cell, g_mean, Fin.sum_univ_two, one_mul, mul_one]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hrew : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) * ∑ c : Fin C, (g 0 c - g 0 c) ^ 2 +
          (1 / 2 : ℝ) * (1 / 2 : ℝ) * ∑ c : Fin C, (g 0 c - g 1 c) ^ 2 +
          ((1 / 2 : ℝ) * (1 / 2 : ℝ) * ∑ c : Fin C, (g 1 c - g 0 c) ^ 2 +
          (1 / 2 : ℝ) * (1 / 2 : ℝ) * ∑ c : Fin C, (g 1 c - g 1 c) ^ 2)) =
        ∑ c : Fin C, ((1 / 2 : ℝ) * (g 0 c - ((1 / 2 : ℝ) * g 0 c + (1 / 2 : ℝ) * g 1 c)) ^ 2 +
          (1 / 2 : ℝ) * (g 1 c - ((1 / 2 : ℝ) * g 0 c + (1 / 2 : ℝ) * g 1 c)) ^ 2) := by
      simp_rw [sub_self, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, zero_add, add_zero]
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    exact hrew.symm.le
  exact ⟨hPart1, hMean_ξ, hNorm_ξ, hMom2_X, hPart4, hPart5, hPart6, hPart7⟩


end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
