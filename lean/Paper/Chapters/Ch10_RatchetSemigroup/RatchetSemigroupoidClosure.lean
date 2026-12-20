module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
public import Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
public import Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric
public import Paper.Library.RatchetFlow.Semigroupoid.RatchetMetricContraction
public import Paper.Library.RatchetFlow.Semigroupoid.UniversalTwoJetSecant

/-!
# `Paper.Chapters.Ch10_RatchetSemigroup.RatchetSemigroupoidClosure`

Chapter 10 (`\label{def:ratchet-metric-flow}`, `\label{prop:ch10-ratchet-metric-algebra}`):
Primal–Dual Ratchet State, Correlation-Immune Adjoint Annihilation, Semigroupoid Composition
Closure, Shear-Free Elevation, and Contrast-Gram Cocycle Assembly.
-/

namespace Paper.Chapters.Ch10_RatchetSemigroup.RatchetSemigroupoidClosure

open scoped BigOperators
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric
open Paper.Library.RatchetFlow.Semigroupoid.UniversalTwoJetSecant
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
export Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
  (RatchetState RatchetFlowCocycle)

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Exact Shear Cancellation in Wedge Area & Schur Quotient**:
Under `A = [[1 + α, 0], [β, 1 + γ]]`, `det(G') = (1 + α)² (1 + γ)² det(G)` (zero `β` dependence)
and `schurFine(G') = (1 + γ)² schurFine(G)` (zero `α` and `β` dependence). -/
theorem shear_invariance_det_and_schur (G : Sym2Metric) (α β γ : ℝ) (hα : 1 + α ≠ 0) :
    let G' := G.congruence (1 + α) 0 β (1 + γ)
    G'.det = (1 + α) ^ 2 * (1 + γ) ^ 2 * G.det ∧
    G'.schurFine = (1 + γ) ^ 2 * G.schurFine := by
  dsimp only
  have hdet : (G.congruence (1 + α) 0 β (1 + γ)).det = (1 + α) ^ 2 * (1 + γ) ^ 2 * G.det := by
    rw [det_congruence]; ring
  refine ⟨hdet, ?_⟩
  by_cases hcc : G.gCC = 0
  · have hcc' : (G.congruence (1 + α) 0 β (1 + γ)).gCC = 0 := by
      unfold Sym2Metric.congruence; rw [hcc]; ring
    simp [Sym2Metric.schurFine, hcc, hcc']
  · unfold Sym2Metric.schurFine
    have hcc' : (G.congruence (1 + α) 0 β (1 + γ)).gCC = (1 + α) ^ 2 * G.gCC := by
      unfold Sym2Metric.congruence; ring
    rw [hdet, hcc']; field_simp [hα, hcc]


/-- **Log-Volume Ratchet Telescoping**:
Along a metric Ratchet trajectory, `log det G(N) - log det G(0) ≥ 2 ∑_{t < N} log(ρ t)`. -/
theorem ratchet_log_det_telescope (G : ℕ → Sym2Metric) (ρ : ℕ → ℝ) (N : ℕ)
    (hG0 : (G 0).IsPD) (hρ : ∀ t < N, 0 < ρ t)
    (hstep : ∀ t < N, RelLowerBound (G t) (G (t + 1)) (ρ t)) :
    2 * ∑ t ∈ Finset.range N, Real.log (ρ t) ≤ Real.log (G N).det - Real.log (G 0).det := by
  have hratchet := ratchet_metric_induction G ρ N hG0 hρ hstep
  have hprod_pos : 0 < ∏ t ∈ Finset.range N, ρ t :=
    Finset.prod_pos fun t ht => hρ t (Finset.mem_range.mp ht)
  have hlog_le := Real.log_le_log (mul_pos (pow_pos hprod_pos 2) hG0.2) hratchet.2.2.2
  rw [Real.log_mul (ne_of_gt (pow_pos hprod_pos 2)) (ne_of_gt hG0.2), Real.log_pow,
    Real.log_prod (fun t ht => ne_of_gt (hρ t (Finset.mem_range.mp ht)))] at hlog_le
  norm_num at hlog_le
  linarith

/-- **Exact One-Step Discrete Ratchet Metric Cocycle Assembly (`G' = A G Aᵀ + E`)**:
When one finite step updates the contrast feature columns `[c', s'] = [c, s] M + [rC, rF]` with
upper-triangular column action `M = [[1 + α, β], [0, 1 + γ]]`, the contrast Gram metric transforms
by lower-triangular congruence `A = Mᵀ = [[1 + α, 0], [β, 1 + γ]]` plus `ratchetDefectVectors`. -/
theorem contrast_gram_cocycle_assembly {m : ℕ} (c s rC rF : Fin m → ℝ) (α β γ : ℝ) :
    let c_lin : Fin m → ℝ := fun i => (1 + α) * c i
    let s_lin : Fin m → ℝ := fun i => β * c i + (1 + γ) * s i
    let c' : Fin m → ℝ := fun i => c_lin i + rC i
    let s' : Fin m → ℝ := fun i => s_lin i + rF i
    Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric.Sym2Metric.ofVectors c' s' =
      (Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric.Sym2Metric.ofVectors c s).congruence (1 + α) 0 β (1 + γ) +
        ratchetDefectVectors c_lin s_lin rC rF := by
  dsimp only
  rw [Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric.Sym2Metric.ofVectors_congruence]
  simp only [zero_mul, add_zero]
  ext
  · simp only [Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric.Sym2Metric.ofVectors,
      Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric.Sym2Metric.add_gCC, ratchetDefectVectors,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric.Sym2Metric.ofVectors,
      Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric.Sym2Metric.add_gCF, ratchetDefectVectors,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric.Sym2Metric.ofVectors,
      Paper.Library.RatchetFlow.Semigroupoid.RatchetMetric.Sym2Metric.add_gFF, ratchetDefectVectors,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Sequential Schur Heights & Lower-Triangular Scaling (`def:ch10-sequential-schur`) -/

open scoped Matrix
open Paper.Library.Common.GramLoewner

/-- Leading `k × k` principal submatrix `G_{[1:k]}` indexed by `Fin k` (`k ≤ r`). -/
def leadingPrincipal {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) (k : ℕ) (hk : k ≤ r) :
    Matrix (Fin k) (Fin k) ℝ :=
  G.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- Sequential Schur height `S_k(G) := det G_{[1:k+1]} / det G_{[1:k]}` (0-based `k : Fin r`).
At `k = 0`, `det G_{[1:0]} = 1` gives `S_0(G) = G 0 0`. -/
def seqSchurHeight {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) (k : Fin r) : ℝ :=
  (leadingPrincipal G (k.val + 1) k.isLt).det /
    (leadingPrincipal G k.val k.isLt.le).det

private lemma sum_castLE_of_zero {r k : ℕ} (hk : k ≤ r) (f : Fin r → ℝ)
    (hf : ∀ a : Fin r, k ≤ a.val → f a = 0) :
    ∑ a : Fin r, f a = ∑ a : Fin k, f (Fin.castLE hk a) := by
  let S : Finset (Fin r) := Finset.univ.image (Fin.castLE hk)
  have hsub : ∑ a ∈ S, f a = ∑ a : Fin r, f a :=
    Finset.sum_subset (Finset.subset_univ S) fun a _ ha =>
      hf a (by
        by_contra hlt
        exact ha (Finset.mem_image.mpr
          ⟨⟨a.val, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, rfl⟩))
  rw [← hsub]
  exact Finset.sum_image fun _ _ _ _ hab => Fin.castLE_injective hk hab

private lemma submatrix_lowerTri_mul {r k : ℕ} (hk : k ≤ r)
    (M X : Matrix (Fin r) (Fin r) ℝ)
    (hM : ∀ i j : Fin r, i < j → M i j = 0) :
    (M * X).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      M.submatrix (Fin.castLE hk) (Fin.castLE hk) *
        X.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  refine sum_castLE_of_zero hk _ fun m hmk => ?_
  have him : Fin.castLE hk i < m :=
    Fin.lt_def.mpr (Nat.lt_of_lt_of_le i.isLt hmk)
  rw [hM _ _ him, zero_mul]

/-- Leading principal determinant scales solely by diagonal entries under any lower-triangular
congruence `L₀ * G * L₀ᵀ` (`\label{lem:ch10-block-schur-transfer}` (3a)). -/
theorem leadingPrincipal_lowerTri_det {r k : ℕ} (hk : k ≤ r)
    (L₀ G : Matrix (Fin r) (Fin r) ℝ)
    (hL₀ : ∀ i j : Fin r, i < j → L₀ i j = 0) :
    (leadingPrincipal (L₀ * G * L₀ᵀ) k hk).det =
      (∏ j : Fin k, L₀ (Fin.castLE hk j) (Fin.castLE hk j) ^ 2) *
        (leadingPrincipal G k hk).det := by
  let f := Fin.castLE hk
  have hGM : (G * L₀ᵀ).submatrix f f =
      G.submatrix f f * (L₀.submatrix f f)ᵀ := by
    have hT : (G * L₀ᵀ).submatrix f f = ((L₀ * Gᵀ).submatrix f f)ᵀ := by
      ext i j
      simp [f, Matrix.mul_apply, mul_comm]
    rw [hT, submatrix_lowerTri_mul hk L₀ Gᵀ hL₀, Matrix.transpose_mul]
    ext i j
    simp [f, Matrix.mul_apply, mul_comm]
  unfold leadingPrincipal
  have hsub : (L₀ * G * L₀ᵀ).submatrix f f =
      L₀.submatrix f f * G.submatrix f f * (L₀.submatrix f f)ᵀ := by
    rw [Matrix.mul_assoc, submatrix_lowerTri_mul hk L₀ (G * L₀ᵀ) hL₀,
      hGM, Matrix.mul_assoc]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have htri : (L₀.submatrix f f).IsLowerTriangular :=
    fun i j hij => hL₀ (f i) (f j) hij
  rw [Matrix.det_of_isLowerTriangular (L₀.submatrix f f) htri]
  simp only [Matrix.submatrix_apply, f]
  rw [mul_right_comm _ (G.submatrix (Fin.castLE hk) (Fin.castLE hk)).det,
    ← sq, Finset.prod_pow]

/-- **Elementwise Lower-Triangular Sequential Schur Height Scaling**
(`\label{lem:ch10-block-schur-transfer}` (3a)):
for lower-triangular `L₀` with nonzero diagonal and any `G`,
`S_k(L₀ * G * L₀ᵀ) = (L₀ k k) ^ 2 * S_k(G)` for every `k : Fin r`. -/
theorem seqSchurHeight_lowerTriangular_congruence {r : ℕ}
    (L₀ G : Matrix (Fin r) (Fin r) ℝ)
    (hL₀ : ∀ i j : Fin r, i < j → L₀ i j = 0)
    (hdiag : ∀ i : Fin r, L₀ i i ≠ 0) (k : Fin r) :
    seqSchurHeight (L₀ * G * L₀ᵀ) k = (L₀ k k) ^ 2 * seqSchurHeight G k := by
  unfold seqSchurHeight
  rw [leadingPrincipal_lowerTri_det k.isLt L₀ G hL₀,
    leadingPrincipal_lowerTri_det k.isLt.le L₀ G hL₀]
  have hprod :
      (∏ j : Fin (k.val + 1),
        L₀ (Fin.castLE k.isLt j) (Fin.castLE k.isLt j) ^ 2) =
      (∏ j : Fin k.val,
        L₀ (Fin.castLE k.isLt.le j) (Fin.castLE k.isLt.le j) ^ 2) *
        (L₀ k k) ^ 2 := by
    rw [Fin.prod_univ_castSucc]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ => rfl) rfl
  have hne :
      (∏ j : Fin k.val,
        L₀ (Fin.castLE k.isLt.le j) (Fin.castLE k.isLt.le j) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero 2 (hdiag _)
  rw [hprod, mul_assoc, mul_div_mul_left _ _ hne, mul_div_assoc]

private lemma leadingPrincipal_posSemidef {r k : ℕ} (hk : k ≤ r)
    {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosSemidef) :
    (leadingPrincipal G k hk).PosSemidef := by
  have hGT : Gᵀ = G := Matrix.isHermitian_iff_isSymm.mp hG.isHermitian
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ?_) fun u => ?_
  · ext i j
    simp only [Matrix.transpose_apply, leadingPrincipal,
      Matrix.submatrix_apply]
    exact congrFun (congrFun hGT _) _
  · let v : Fin r → ℝ :=
      fun i => if h : i.val < k then u ⟨i.val, h⟩ else 0
    have heq : u ⬝ᵥ (leadingPrincipal G k hk *ᵥ u) = v ⬝ᵥ (G *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      symm
      rw [sum_castLE_of_zero hk _ fun i hi => by simp [v, not_lt.mpr hi]]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_castLE_of_zero hk _ fun j hj => by simp [v, not_lt.mpr hj]]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [v, leadingPrincipal, Fin.val_castLE, i.isLt, j.isLt]
    rw [star_trivial, heq]
    simpa [star_trivial] using hG.dotProduct_mulVec_nonneg v

/-- **Lower-Triangular Sequential Schur Monotonicity (PSD/PD)**:
if `G.PosSemidef`, `L₀` is lower-triangular with nonzero diagonal, and
`∀ k, ρ k ≤ (L₀ k k) ^ 2`, then `ρ k * S_k(G) ≤ S_k(L₀ * G * L₀ᵀ)` for all `k`. -/
theorem seqSchurHeight_lowerTriangular_ge_of_psd {r : ℕ}
    (L₀ G : Matrix (Fin r) (Fin r) ℝ) (ρ : Fin r → ℝ)
    (hG : G.PosSemidef)
    (hL₀ : ∀ i j : Fin r, i < j → L₀ i j = 0)
    (hdiag : ∀ i : Fin r, L₀ i i ≠ 0)
    (hρ : ∀ k : Fin r, ρ k ≤ (L₀ k k) ^ 2) (k : Fin r) :
    ρ k * seqSchurHeight G k ≤ seqSchurHeight (L₀ * G * L₀ᵀ) k := by
  rw [seqSchurHeight_lowerTriangular_congruence L₀ G hL₀ hdiag k]
  have hnum : 0 ≤ (leadingPrincipal G (k.val + 1) k.isLt).det :=
    Paper.Library.Common.SchurLDLTAlgebra.posSemidef_det_ge_zero
      (leadingPrincipal_posSemidef k.isLt hG)
  have hden : 0 ≤ (leadingPrincipal G k.val k.isLt.le).det :=
    Paper.Library.Common.SchurLDLTAlgebra.posSemidef_det_ge_zero
      (leadingPrincipal_posSemidef k.isLt.le hG)
  exact mul_le_mul_of_nonneg_right (hρ k) (div_nonneg hnum hden)

lemma seqSchurHeight_fin_two (G : Matrix (Fin 2) (Fin 2) ℝ) :
    seqSchurHeight G 0 = G 0 0 ∧ seqSchurHeight G 1 = G.det / G 0 0 := by
  have h0 : (leadingPrincipal G 0 (by omega)).det = 1 := by
    simp [Matrix.det_isEmpty]
  have h1 : (leadingPrincipal G 1 (by omega)).det = G 0 0 := by
    rw [Matrix.det_fin_one]
    rfl
  have h2 : leadingPrincipal G 2 (by omega) = G := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · unfold seqSchurHeight
    change (leadingPrincipal G 1 (by omega)).det /
      (leadingPrincipal G 0 (by omega)).det = G 0 0
    rw [h1, h0, div_one]
  · unfold seqSchurHeight
    change (leadingPrincipal G 2 (by omega)).det /
      (leadingPrincipal G 1 (by omega)).det = G.det / G 0 0
    rw [h2, h1]

/-! ## Worked Rank-2 Loewner Failure Witnesses (`rem:ch10-shear-worked`) -/

/-- **Worked Witness (a) — Pure Shear (`rem:ch10-shear-worked` (ii))**:
for any `γ ≠ 0`, `L = [[1, 0], [γ, 1]]` preserves `S_0 = 1`, `S_1 = 1`, and
`det = 1` on `I₂`, yet violates `L * I₂ * Lᵀ ⪰ I₂` at `z = (-γ, 1)`. -/
theorem worked_pure_shear_breaks_loewner_preserves_schur
    (γ : ℝ) (hγ : γ ≠ 0) :
    let L : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![γ, 1]]
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G' := L * I₂ * Lᵀ
    seqSchurHeight G' 0 = 1 ∧ seqSchurHeight G' 1 = 1 ∧
    G'.det = 1 ∧ I₂.det = 1 ∧ ¬ RelLower I₂ G' 1 := by
  intro L I₂ G'
  have hlow : ∀ i j : Fin 2, i < j → L i j = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [L]
  have hdiag : ∀ i : Fin 2, L i i ≠ 0 := fun i => by
    fin_cases i <;> norm_num [L]
  have hI0 : seqSchurHeight I₂ 0 = 1 := by
    rw [(seqSchurHeight_fin_two I₂).1]
    rfl
  have hI1 : seqSchurHeight I₂ 1 = 1 := by
    rw [(seqSchurHeight_fin_two I₂).2, show I₂.det = 1 from Matrix.det_one]
    simp [I₂]
  have hS0 : seqSchurHeight G' 0 = 1 := by
    rw [seqSchurHeight_lowerTriangular_congruence L I₂ hlow hdiag 0, hI0]
    norm_num [L]
  have hS1 : seqSchurHeight G' 1 = 1 := by
    rw [seqSchurHeight_lowerTriangular_congruence L I₂ hlow hdiag 1, hI1]
    norm_num [L]
  have hdet : G'.det = 1 := by
    have hLdet : L.det = 1 := by simp only [Matrix.det_fin_two]; simp [L]
    rw [show G' = L * I₂ * Lᵀ from rfl, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, show I₂.det = 1 from Matrix.det_one, hLdet]
    norm_num
  refine ⟨hS0, hS1, hdet, Matrix.det_one, fun hrel => ?_⟩
  have hq := hrel ![-γ, 1]
  rw [show G' = L * I₂ * Lᵀ from rfl, quadForm_congruence] at hq
  simp only [quadForm, I₂, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Matrix.transpose_apply] at hq
  simp [L] at hq
  nlinarith [sq_pos_of_ne_zero hγ]

/-- **Worked Witness (b) — Non-Commuting PSD Conjugation (`rem:ch10-shear-worked` (i))**:
for `P = diag(1, 0)` and `K = (1/2) [[1, -1], [-1, 1]]`, both are PSD and fail to
commute, while `(I + K) P (I + K) - P` evaluates to `-3/4 < 0` at `z = (1, 2)`. -/
theorem worked_noncommuting_psd_conjugation_breaks_loewner :
    let P : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
    let K : Matrix (Fin 2) (Fin 2) ℝ := ![![1 / 2, -1 / 2], ![-1 / 2, 1 / 2]]
    let z : Fin 2 → ℝ := ![1, 2]
    P.PosSemidef ∧ K.PosSemidef ∧ P * K ≠ K * P ∧
    quadForm ((1 + K) * P * (1 + K) - P) z = -(3 / 4) ∧
    ¬ RelLower P ((1 + K) * P * (1 + K)) 1 := by
  intro P K z
  have hP : P.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_of_transpose_eq ?_) fun u => ?_
    · ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [P]
    · rw [star_trivial]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, P]
      nlinarith [sq_nonneg (u 0)]
  have hK : K.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_of_transpose_eq ?_) fun u => ?_
    · ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [K]
    · rw [star_trivial]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, K]
      nlinarith [sq_nonneg (u 0 - u 1)]
  have hnc : P * K ≠ K * P := fun h => by
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num [P, K] at h01
  have hval : quadForm ((1 + K) * P * (1 + K) - P) z = -(3 / 4) := by
    simp only [quadForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply]
    norm_num [P, K, z]
  refine ⟨hP, hK, hnc, hval, fun hrel => ?_⟩
  have hq := hrel z
  have hsub : quadForm ((1 + K) * P * (1 + K) - P) z =
      quadForm ((1 + K) * P * (1 + K)) z - quadForm P z := by
    simp [quadForm, Matrix.sub_mulVec, dotProduct_sub]
  linarith

/-- **Worked Witness (c) — Anisotropic Contraction/Expansion & Non-Commuting Borel Pair**
(`rem:ch10-shear-worked` (iii)):
1. For `A = diag(3, 21/20)` on PD `G₁ = [[1, 9/10], [9/10, 1]]`, `G₂ = A G₁ Aᵀ`
   violates both `G₂ ⪰ G₁` (`-2.6875`) and `G₂ ⪰ (21/20)² G₁` (`-3.159`) at `(-1, 3)`,
   yet preserves exact Schur ratios `S_0(G₂) = 9 S_0(G₁)` and
   `S_1(G₂) = (21/20)² S_1(G₁)`.
2. For `D = diag(2, 1/2)` and `L = [[1, 0], [γ, 1]]` (`γ ≠ 0`), `D * L ≠ L * D`,
   `det((D L) I₂ (D L)ᵀ) = 1`, `S_0 = 4`, `S_1 = 1/4`, while `¬ RelLower I₂ _ 1`. -/
theorem worked_anisotropic_and_noncommuting_borel_witness
    (γ : ℝ) (hγ : γ ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![3, 0], ![0, 21 / 20]]
    let G₁ : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 9 / 10], ![9 / 10, 1]]
    let G₂ := A * G₁ * Aᵀ
    let z : Fin 2 → ℝ := ![-1, 3]
    let D : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 1 / 2]]
    let L : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![γ, 1]]
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    (G₁.PosDef ∧
      quadForm (G₂ - G₁) z = -(43 / 16) ∧
      quadForm (G₂ - (21 / 20 : ℝ) ^ 2 • G₁) z = -(3159 / 1000) ∧
      ¬ RelLower G₁ G₂ 1 ∧
      ¬ RelLower G₁ G₂ ((21 / 20 : ℝ) ^ 2) ∧
      seqSchurHeight G₂ 0 = 9 * seqSchurHeight G₁ 0 ∧
      seqSchurHeight G₂ 1 = (21 / 20 : ℝ) ^ 2 * seqSchurHeight G₁ 1) ∧
    (D * L ≠ L * D ∧
      ((D * L) * I₂ * (D * L)ᵀ).det = 1 ∧
      seqSchurHeight ((D * L) * I₂ * (D * L)ᵀ) 0 = 4 ∧
      seqSchurHeight ((D * L) * I₂ * (D * L)ᵀ) 1 = 1 / 4 ∧
      ¬ RelLower I₂ ((D * L) * I₂ * (D * L)ᵀ) 1) := by
  intro A G₁ G₂ z D L I₂
  have hG1 : G₁.PosDef := by
    refine posDef_of_quad_pos (isHermitian_of_transpose_eq ?_) fun u hu => ?_
    · ext i j; rw [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> simp [G₁]
    · have hq : u ⬝ᵥ (G₁ *ᵥ u) =
          (u 0 + (9 / 10 : ℝ) * u 1) ^ 2 + (19 / 100 : ℝ) * u 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, G₁]
        ring
      rw [hq]
      by_cases h1 : u 1 = 0
      · have h0 : u 0 ≠ 0 := fun h0 =>
          hu (funext fun i => by fin_cases i <;> simp [h0, h1])
        simp [h1]
        exact sq_pos_of_ne_zero h0
      · nlinarith [sq_nonneg (u 0 + (9 / 10 : ℝ) * u 1), sq_pos_of_ne_zero h1]
  have hAlow : ∀ i j : Fin 2, i < j → A i j = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hAdiag : ∀ i : Fin 2, A i i ≠ 0 := fun i => by
    fin_cases i <;> norm_num [A]
  have hq1 : quadForm (G₂ - G₁) z = -(43 / 16) := by
    simp only [quadForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two, G₂,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
    norm_num [A, G₁, z]
  have hq2 : quadForm (G₂ - (21 / 20 : ℝ) ^ 2 • G₁) z = -(3159 / 1000) := by
    simp only [quadForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two, G₂,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply]
    norm_num [A, G₁, z]
  have hnot1 : ¬ RelLower G₁ G₂ 1 := fun hrel => by
    have hq := hrel z
    have hs : quadForm (G₂ - G₁) z = quadForm G₂ z - quadForm G₁ z := by
      simp [quadForm, Matrix.sub_mulVec, dotProduct_sub]
    linarith
  have hnot2 : ¬ RelLower G₁ G₂ ((21 / 20 : ℝ) ^ 2) := fun hrel => by
    have hq := hrel z
    have hs : quadForm (G₂ - (21 / 20 : ℝ) ^ 2 • G₁) z =
        quadForm G₂ z - (21 / 20 : ℝ) ^ 2 * quadForm G₁ z := by
      simp [quadForm, Matrix.sub_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  have hAS0 : seqSchurHeight G₂ 0 = 9 * seqSchurHeight G₁ 0 := by
    rw [seqSchurHeight_lowerTriangular_congruence A G₁ hAlow hAdiag 0]
    norm_num [A]
  have hAS1 : seqSchurHeight G₂ 1 = (21 / 20 : ℝ) ^ 2 * seqSchurHeight G₁ 1 := by
    rw [seqSchurHeight_lowerTriangular_congruence A G₁ hAlow hAdiag 1]
    simp [A]
  have hnc : D * L ≠ L * D := fun h => by
    have h10 := congrFun (congrFun h 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h10
    simp [D, L] at h10
    exact hγ (by linarith)
  have hDL00 : (D * L) 0 0 = 2 := by rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [D, L]
  have hDL11 : (D * L) 1 1 = 1 / 2 := by rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [D, L]
  have hDLlow : ∀ i j : Fin 2, i < j → (D * L) i j = 0 := fun i j hij => by
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [D, L]
    · exact (Nat.not_lt_zero _ (Fin.lt_def.mp hij)).elim
    · exact (lt_irrefl _ hij).elim
  have hDLdiag : ∀ i : Fin 2, (D * L) i i ≠ 0 := fun i => by
    fin_cases i
    · change (D * L) 0 0 ≠ 0; rw [hDL00]; norm_num
    · change (D * L) 1 1 ≠ 0; rw [hDL11]; norm_num
  have hDLdet : ((D * L) * I₂ * (D * L)ᵀ).det = 1 := by
    have hDdet : D.det = 1 := by simp only [Matrix.det_fin_two]; norm_num [D]
    have hLdet : L.det = 1 := by simp only [Matrix.det_fin_two]; simp [L]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      show I₂.det = 1 from Matrix.det_one, Matrix.det_mul, hDdet, hLdet]
    norm_num
  have hI0 : seqSchurHeight I₂ 0 = 1 := by
    rw [(seqSchurHeight_fin_two I₂).1]; rfl
  have hI1 : seqSchurHeight I₂ 1 = 1 := by
    rw [(seqSchurHeight_fin_two I₂).2, show I₂.det = 1 from Matrix.det_one]; simp [I₂]
  have hDLS0 : seqSchurHeight ((D * L) * I₂ * (D * L)ᵀ) 0 = 4 := by
    rw [seqSchurHeight_lowerTriangular_congruence (D * L) I₂ hDLlow hDLdiag 0, hI0, hDL00]
    norm_num
  have hDLS1 : seqSchurHeight ((D * L) * I₂ * (D * L)ᵀ) 1 = 1 / 4 := by
    rw [seqSchurHeight_lowerTriangular_congruence (D * L) I₂ hDLlow hDLdiag 1, hI1, hDL11]
    norm_num
  have hDLnot : ¬ RelLower I₂ ((D * L) * I₂ * (D * L)ᵀ) 1 := fun hrel => by
    have hq := hrel ![-γ, 4]
    rw [quadForm_congruence] at hq
    simp only [quadForm, I₂, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Matrix.transpose_apply, Matrix.mul_apply] at hq
    simp [D, L] at hq
    nlinarith [sq_nonneg γ]
  exact ⟨⟨hG1, hq1, hq2, hnot1, hnot2, hAS0, hAS1⟩,
    ⟨hnc, hDLdet, hDLS0, hDLS1, hDLnot⟩⟩

end
end
end Paper.Chapters.Ch10_RatchetSemigroup.RatchetSemigroupoidClosure
