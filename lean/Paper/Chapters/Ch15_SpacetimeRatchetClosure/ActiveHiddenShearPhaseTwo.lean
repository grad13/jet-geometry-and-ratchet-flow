module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanDischarge.ActiveShellStability
public import Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BregmanCELoewnerCone
public import Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
public import Paper.Library.Common.SchurRationalMatrixLemmas

/-!
# `Paper.Chapters.Ch15_SpacetimeRatchetClosure.ActiveHiddenShearPhaseTwo`

Phase-II active hidden-layer low-rank coherent shear closure with minimal algebraic hypotheses
(pure-`(M2)`, limit-purged, `0 sorry`, `0` duplicated proofs), composing
`BregmanDischarge/ActiveShellStability`, `LargeStepCatapultShear`, `EndToEnd/BregmanCELoewnerCone`,
and `RatchetFlowCocycle`:
1. **Section 1 — Exact Frobenius Pythagoras**: `A_t - A_{T_1} = δU * Qᵀ + δΔ_res` (`δΔ_res * Q = 0`,
   `Qᵀ * Q = 1`) splits orthogonally in Frobenius energy, recovers `δU = (A_t - A_{T_1}) * Q`, and
   decouples identically on `ker Qᵀ`.
2. **Section 2 — Moving-Frame Active Gram Boost & Loewner Cone Propagation**: Exact `det(1 + η M)^2`
   moving-frame Gram elevation under `H_{t+1} = H_t * (1 + η • M) + E_perp` (`H_tᵀ * E_perp = 0`),
   `RatchetFlowCocycle` chain composition, Frobenius-ball stability bridge, and Phase-II bilateral
   Loewner cone propagation via `unified_two_phase_loewner_cone_corollary`.
3. **Section 3 — Non-Lazy `‖δU‖_F` Lower Bound & Zero-Cancellation**: Zero cancellation between
   Stage-1 coherent shear `U_1`, Phase-II shear `δU`, and orthogonal residuals `Δ_1 + δΔ_res`, plus
   `(η, T, m)`-free non-lazy `‖δU‖_F` lower bounds and combined-shear active-bulk unsaturation.
-/

@[expose] public section
namespace Paper.Chapters.Ch15_SpacetimeRatchetClosure.ActiveHiddenShearPhaseTwo

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.Common.GramLoewner
  (gram pairing quadForm RelLower grassmannAlign gram_isHermitian quadForm_add
   quadForm_gram_nonneg posDef_of_quad_pos relLower_posDef relLower_det_transfer)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
  (frobInner frobInner_mul_left frobSq_nonneg frobSq_add_of_orthog frobSq_isometry_of_gram_one
   blockCols orthoFine orthoFine_orthog_and_gram block_gram_det_eq_mul_schurFine)
open Paper.Library.RatchetFlow.Semigroupoid.GeneralDimCocycle (det_gram_mul_right)
open Paper.Library.RatchetFlow.Semigroupoid.RatchetFlowCocycle
  (RatchetState RatchetFlowCocycle coherent_shear_annihilation)
open Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (frobSq_transpose active_shell_coercivity_stable_on_ball active_shell_gram_posDef_and_det)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear
  (mat_mulVec_norm_le_frob fullBareStack)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear.OrderKJetMotherWavelet
  (large_step_catapult_ce_attenuation_and_macro_movement low_rank_valley_shear_decouples_t_ge_one)
open Paper.Library.CoherentFitting.SpacetimeClosure.TwoPhaseJetRatchetClosure
  (InBilateralLoewnerCone bulkNeurons outlierPairing ratchetDropSum)
open Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
  (unified_two_phase_loewner_cone_corollary)
open Paper.Library.Common.SchurLDLTAlgebra (posDef_det_gt_zero)
open Paper.Library.Common.SchurRationalMatrixLemmas (posDef_rational_floor)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Exact Frobenius Pythagoras for Coherent Shear + Orthogonal Residual -/

private lemma frobInner_transpose {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner Aᵀ Bᵀ = frobInner A B := by
  unfold frobInner; simp only [Matrix.transpose_apply]; exact Finset.sum_comm

/-- Right multiplication by `Qᵀ` (`Qᵀ * Q = 1`) preserves squared Frobenius norm identically. -/
lemma frobSq_mul_transpose_orth {m₁ m₂ r_task : ℕ}
    (Q : Matrix (Fin m₁) (Fin r_task) ℝ) (hQ : Qᵀ * Q = 1) (U : Matrix (Fin m₂) (Fin r_task) ℝ) :
    frobSq (U * Qᵀ) = frobSq U := by
  rw [← frobSq_transpose (U * Qᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
    frobSq_isometry_of_gram_one Q hQ Uᵀ, frobSq_transpose]

/-- Right multiplication by `Qᵀ` (`Qᵀ * Q = 1`) preserves Frobenius inner product identically. -/
lemma frobInner_mul_transpose_orth {m₁ m₂ r_task : ℕ}
    (Q : Matrix (Fin m₁) (Fin r_task) ℝ) (hQ : Qᵀ * Q = 1)
    (U₁ U₂ : Matrix (Fin m₂) (Fin r_task) ℝ) :
    frobInner (U₁ * Qᵀ) (U₂ * Qᵀ) = frobInner U₁ U₂ := by
  rw [← frobInner_transpose (U₁ * Qᵀ) (U₂ * Qᵀ), Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, frobInner_mul_left, ← Matrix.mul_assoc, hQ, Matrix.one_mul,
    frobInner_transpose]

/-- **Exact Frobenius Pythagoras for Coherent Shear + Orthogonal Residual**:
Whenever `A_t - A_T1 = δU * Qᵀ + δΔ_res` with `Qᵀ * Q = 1` and `δΔ_res * Q = 0`, the two terms are
Frobenius-orthogonal, satisfy `frobSq (A_t - A_T1) = frobSq δU + frobSq δΔ_res`, recover
`δU = (A_t - A_T1) * Q`, and decouple identically on `ker Qᵀ`. -/
theorem active_hidden_shear_frob_pythagoras {m₁ m₂ r_task : ℕ}
    (A_T1 A_t δΔ_res : Matrix (Fin m₂) (Fin m₁) ℝ)
    (δU : Matrix (Fin m₂) (Fin r_task) ℝ) (Q : Matrix (Fin m₁) (Fin r_task) ℝ)
    (hQ : Qᵀ * Q = 1) (hsplit : A_t - A_T1 = δU * Qᵀ + δΔ_res) (horth : δΔ_res * Q = 0) :
    frobInner (δU * Qᵀ) δΔ_res = 0 ∧
    frobSq (A_t - A_T1) = frobSq δU + frobSq δΔ_res ∧
    (A_t - A_T1) * Q = δU ∧
    (A_t - A_T1) - ((A_t - A_T1) * Q) * Qᵀ = δΔ_res ∧
    (frobSq δU ≤ frobSq (A_t - A_T1) ∧ frobSq δΔ_res ≤ frobSq (A_t - A_T1)) ∧
    (∀ v_perp : Fin m₁ → ℝ, Qᵀ *ᵥ v_perp = 0 →
      (δU * Qᵀ) *ᵥ v_perp = 0 ∧ (A_t - A_T1) *ᵥ v_perp = δΔ_res *ᵥ v_perp) ∧
    (∀ {r : ℕ} (H_perp : Matrix (Fin m₁) (Fin r) ℝ),
      (∀ j : Fin r, Qᵀ *ᵥ (fun i => H_perp i j) = 0) →
      (A_t - A_T1) * H_perp = δΔ_res * H_perp) := by
  have hInner : frobInner (δU * Qᵀ) δΔ_res = 0 := by
    rw [← frobInner_transpose (δU * Qᵀ) δΔ_res, Matrix.transpose_mul, Matrix.transpose_transpose,
      frobInner_mul_left, ← Matrix.transpose_mul, horth, Matrix.transpose_zero]
    simp [frobInner]
  have hPyth : frobSq (A_t - A_T1) = frobSq δU + frobSq δΔ_res := by
    rw [hsplit, frobSq_add_of_orthog _ _ hInner, frobSq_mul_transpose_orth Q hQ δU]
  have hProj : (A_t - A_T1) * Q = δU := by
    rw [hsplit, Matrix.add_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, horth, add_zero]
  have hRes : (A_t - A_T1) - ((A_t - A_T1) * Q) * Qᵀ = δΔ_res := by
    rw [hProj, hsplit, add_sub_cancel_left]
  refine ⟨hInner, hPyth, hProj, hRes,
    ⟨by linarith [frobSq_nonneg δΔ_res], by linarith [frobSq_nonneg δU]⟩,
    fun v_perp hv => ?_, fun {r} H_perp hHp => ?_⟩
  · have h0 : (δU * Qᵀ) *ᵥ v_perp = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    exact ⟨h0, by rw [hsplit, Matrix.add_mulVec, h0, zero_add]⟩
  · rw [hsplit, Matrix.add_mul, (coherent_shear_annihilation δU Q H_perp hHp).2, zero_add]

/-- Every increment `A_t - A_T1` canonically splits along any orthonormal `Q` (`Qᵀ * Q = 1`) with
`δU = (A_t - A_T1) * Q`, `δΔ_res * Q = 0`, and exact Frobenius Pythagoras. -/
theorem canonical_shear_residual_pythagoras {m₁ m₂ r_task : ℕ}
    (A_T1 A_t : Matrix (Fin m₂) (Fin m₁) ℝ) (Q : Matrix (Fin m₁) (Fin r_task) ℝ)
    (hQ : Qᵀ * Q = 1) :
    let δU : Matrix (Fin m₂) (Fin r_task) ℝ := (A_t - A_T1) * Q
    let δΔ_res : Matrix (Fin m₂) (Fin m₁) ℝ := (A_t - A_T1) - δU * Qᵀ
    A_t - A_T1 = δU * Qᵀ + δΔ_res ∧ δΔ_res * Q = 0 ∧
    frobSq (A_t - A_T1) = frobSq δU + frobSq δΔ_res := by
  intro δU δΔ_res
  have hsplit : A_t - A_T1 = δU * Qᵀ + δΔ_res := (add_sub_cancel _ _).symm
  have horth : δΔ_res * Q = 0 := by
    dsimp [δΔ_res, δU]
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hQ, Matrix.mul_one, sub_self]
  exact ⟨hsplit, horth, (active_hidden_shear_frob_pythagoras A_T1 A_t δΔ_res δU Q hQ hsplit horth).2.1⟩

/-! ## Section 2 — Moving-Frame Active Gram Boost `det(I + η M)^2` & Loewner Cone Propagation -/

/-- **Moving-Frame Active Gram Boost (`det(1 + η M)^2` & Relative Loewner Elevation)**:
For `H_next = H_t * (1 + η • M) + E_perp` with `pairing H_t E_perp = 0`:
exact Gram split, coherent determinant boost `det(1 + η M)^2`, orthogonal-residual-immune `PosDef`
and determinant lower bound, symmetric-part Loewner elevation `RelLower (gram H_t) (gram H_next) (1 + η κ)`
(without assuming `M` symmetric), and Borel triangular diagonal product identity. -/
theorem moving_frame_active_gram_boost {m r : ℕ}
    (H_t H_next E_perp : Matrix (Fin m) (Fin r) ℝ) (M : Matrix (Fin r) (Fin r) ℝ) (η : ℝ)
    (hstep : H_next = H_t * (1 + η • M) + E_perp) (horth : pairing H_t E_perp = 0) :
    let B : Matrix (Fin r) (Fin r) ℝ := 1 + η • M
    gram H_next = Bᵀ * gram H_t * B + gram E_perp ∧
    (gram (H_t * B)).det = B.det ^ 2 * (gram H_t).det ∧
    ((gram H_t).PosDef → B.det ≠ 0 →
      (gram H_next).PosDef ∧ B.det ^ 2 * (gram H_t).det ≤ (gram H_next).det) ∧
    (∀ κ : ℝ, 0 ≤ η →
      (∀ u : Fin r → ℝ, κ * quadForm (gram H_t) u ≤ quadForm (Mᵀ * gram H_t + gram H_t * M) u) →
      RelLower (gram H_t) (gram H_next) (1 + η * κ) ∧
      ((gram H_t).PosDef → 0 < 1 + η * κ →
        (gram H_next).PosDef ∧ (1 + η * κ) ^ r * (gram H_t).det ≤ (gram H_next).det)) ∧
    (((∀ i j : Fin r, j < i → M i j = 0) ∨ (∀ i j : Fin r, i < j → M i j = 0)) →
      B.det ^ 2 = (∏ i : Fin r, (1 + η * M i i)) ^ 2) := by
  intro B
  have hcross1 : (H_t * B)ᵀ * E_perp = 0 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc]; change Bᵀ * pairing H_t E_perp = 0
    rw [horth, Matrix.mul_zero]
  have hcross2 : E_perpᵀ * (H_t * B) = 0 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hcross1
  have hHB_gram : gram (H_t * B) = Bᵀ * gram H_t * B := by
    simp [gram, Matrix.transpose_mul, Matrix.mul_assoc]
  have hstep' : H_next = H_t * B + E_perp := hstep
  have hGram : gram H_next = Bᵀ * gram H_t * B + gram E_perp := by
    rw [hstep']; unfold gram
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add (H_t * B)ᵀ, Matrix.mul_add E_perpᵀ,
      hcross1, hcross2, add_zero, zero_add]
    exact congrArg (· + E_perpᵀ * E_perp) hHB_gram
  have hRel1 : RelLower (gram (H_t * B)) (gram H_next) 1 := fun u => by
    rw [one_mul, hGram, ← hHB_gram, quadForm_add]; linarith [quadForm_gram_nonneg E_perp u]
  have hDetCoh : (gram (H_t * B)).det = B.det ^ 2 * (gram H_t).det := det_gram_mul_right H_t B
  refine ⟨hGram, hDetCoh, ?_, ?_, ?_⟩
  · intro hPD hBdet
    have hHB_pd : (gram (H_t * B)).PosDef := posDef_of_quad_pos (gram_isHermitian _) fun u hu => by
      have hBu : B *ᵥ u ≠ 0 := fun h0 => hu (Matrix.eq_zero_of_mulVec_eq_zero hBdet h0)
      have hq : u ⬝ᵥ (gram (H_t * B) *ᵥ u) = (B *ᵥ u) ⬝ᵥ (gram H_t *ᵥ (B *ᵥ u)) := by
        rw [hHB_gram, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hq]; exact hPD.dotProduct_mulVec_pos hBu
    have hdet := relLower_det_transfer hHB_pd (gram_isHermitian H_next) zero_le_one hRel1
    rw [one_pow, one_mul, hDetCoh] at hdet
    exact ⟨relLower_posDef hHB_pd (gram_isHermitian H_next) zero_lt_one hRel1, hdet⟩
  · intro κ hη hsym
    have hRel : RelLower (gram H_t) (gram H_next) (1 + η * κ) := fun u => by
      have hB_exp : Bᵀ * gram H_t * B =
          gram H_t + η • (Mᵀ * gram H_t + gram H_t * M) + (η ^ 2) • gram (H_t * M) := by
        dsimp [B, gram]
        simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
          Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, smul_add, smul_smul, sq, Matrix.transpose_mul, Matrix.mul_assoc]
        abel
      have hqs : ∀ (c : ℝ) (G : Matrix (Fin r) (Fin r) ℝ), quadForm (c • G) u = c * quadForm G u :=
        fun c G => by simp [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hGram, hB_exp, quadForm_add, quadForm_add, quadForm_add, hqs, hqs]
      linarith [mul_le_mul_of_nonneg_left (hsym u) hη,
        mul_nonneg (sq_nonneg η) (quadForm_gram_nonneg (H_t * M) u), quadForm_gram_nonneg E_perp u]
    exact ⟨hRel, fun hPD hρ =>
      ⟨relLower_posDef hPD (gram_isHermitian H_next) hρ hRel,
       relLower_det_transfer hPD (gram_isHermitian H_next) hρ.le hRel⟩⟩
  · rintro (hU | hL)
    · have hBU : B.IsUpperTriangular := fun i j hij => by
        have hlt : j < i := hij
        simp [B, ne_of_gt hlt, hU i j hlt]
      rw [Matrix.det_of_isUpperTriangular hBU]; simp [B]
    · have hBL : B.IsLowerTriangular := fun i j hij => by
        have hlt : i < j := hij
        simp [B, ne_of_lt hlt, hL i j hlt]
      rw [Matrix.det_of_isLowerTriangular B hBL]; simp [B]

/-- **Moving-Frame `RatchetFlowCocycle` Chain Composition**:
Wires `moving_frame_active_gram_boost` into `RatchetFlowCocycle.chain_closure` across any `K`-step
moving-frame chain `H_{t+1} = H_t * (1 + η • M_t) + E_t`. -/
theorem moving_frame_ratchet_cocycle_chain {m r : ℕ} (K : ℕ)
    (S : ℕ → RatchetState m r) (W_0 : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (M : ℕ → Matrix (Fin r) (Fin r) ℝ) (E_perp : ℕ → Matrix (Fin m) (Fin r) ℝ)
    (η : ℝ) (κ β : ℕ → ℝ) (hη : 0 ≤ η)
    (hpull : ∀ t, t < K → (S t).V = (W_0 t)ᵀ * (S (t + 1)).V)
    (hstep : ∀ t, t < K → (S (t + 1)).H_coh = (S t).H_coh * (1 + η • M t) + E_perp t)
    (horth : ∀ t, t < K → pairing (S t).H_coh (E_perp t) = 0)
    (hsym : ∀ t, t < K → ∀ u : Fin r → ℝ,
      κ t * quadForm (gram (S t).H_coh) u ≤
        quadForm ((M t)ᵀ * gram (S t).H_coh + gram (S t).H_coh * M t) u)
    (hρ : ∀ t, t < K → 0 < 1 + η * κ t) (hβ : ∀ t, t < K → 0 ≤ β t)
    (hperp : ∀ t, t < K → (S (t + 1)).norm_perp ≤ β t * (S t).norm_perp) :
    (∏ t ∈ Finset.range K, (1 + η * κ t)) ^ r * (gram (S 0).H_coh).det ≤ (gram (S K).H_coh).det ∧
    (S K).norm_perp / (gram (S K).H_coh).det ≤
      (∏ t ∈ Finset.range K, β t / (1 + η * κ t) ^ r) * ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
    frobSq (S K).H_perp / (gram (S K).H_coh).det ≤
      (∏ t ∈ Finset.range K, β t / (1 + η * κ t) ^ r) * ((S 0).norm_perp / (gram (S 0).H_coh).det) ∧
    (∃ W_chain : Matrix (Fin m) (Fin m) ℝ,
      (S 0).V = W_chainᵀ * (S K).V ∧ pairing (S K).V (W_chain * (S 0).H_perp) = 0) := by
  let F : ∀ t, t < K → RatchetFlowCocycle (S t) (S (t + 1)) (1 + η * κ t) (β t) := fun t ht =>
    { W_0 := W_0 t, dual_pullback := hpull t ht, rho_pos := hρ t ht, beta_nonneg := hβ t ht,
      coh_relLower :=
        ((moving_frame_active_gram_boost (S t).H_coh (S (t + 1)).H_coh (E_perp t) (M t) η
          (hstep t ht) (horth t ht)).2.2.2.1 (κ t) hη (hsym t ht)).1,
      perp_contraction := hperp t ht }
  have hcl := RatchetFlowCocycle.chain_closure S (fun t => 1 + η * κ t) β K F
  let Fc := RatchetFlowCocycle.chainCocycle S (fun t => 1 + η * κ t) β K F
  exact ⟨hcl.1, hcl.2.1, hcl.2.2, ⟨Fc.W_0, Fc.dual_pullback, Fc.carrier_annihilates⟩⟩

/-- **Frobenius-Ball Active-Shell Stability & Eigenvalue Floor Bridge**:
Composes `active_shell_coercivity_stable_on_ball` and `active_shell_gram_posDef_and_det` on any
Frobenius ball `‖H - H_0‖_F ≤ B_H ≤ (1 / 4) √μ_act`. -/
theorem active_shell_ball_eigenvalue_floor_at_T1 {N m r_task C : ℕ}
    (U : Matrix (Fin N) (Fin r_task) ℝ) (H_0 H : Matrix (Fin N) (Fin m) ℝ)
    {μ_act δ_0 Λ_0 B_H : ℝ} (hU : Uᵀ * U = 1) (hμ : 0 < μ_act) (hδ0 : 0 ≤ δ_0) (hΛ0 : 0 ≤ Λ_0)
    (hBH0 : 0 ≤ B_H) (hBH_act : B_H ≤ (1 / 4 : ℝ) * Real.sqrt μ_act)
    (hDiff : Real.sqrt (frobSq (H - H_0)) ≤ B_H)
    (hCoerc0 : ∀ v : Fin r_task → ℝ, μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * H_0)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H_0)ᵀ *ᵥ v))
    (hLeak0 : ∀ Z : Matrix (Fin N) (Fin C) ℝ, frobSq ((H_0 - U * (Uᵀ * H_0))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z)
    (hOp0 : ∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (H_0 * G) ≤ Λ_0 ^ 2 * frobSq G) :
    let G_coh := gram (Uᵀ * H)ᵀ
    (∀ v : Fin r_task → ℝ, ((9 / 16 : ℝ) * μ_act) * (v ⬝ᵥ v) ≤ quadForm G_coh v) ∧
    G_coh.PosDef ∧ ((9 / 16 : ℝ) * μ_act) ^ r_task ≤ G_coh.det ∧
    (∀ Z : Matrix (Fin N) (Fin C) ℝ, frobSq ((H - U * (Uᵀ * H))ᵀ * Z) ≤ (δ_0 + B_H) ^ 2 * frobSq Z) ∧
    (∀ G : Matrix (Fin m) (Fin C) ℝ, frobSq (H * G) ≤ (Λ_0 + B_H) ^ 2 * frobSq G) := by
  intro G_coh
  obtain ⟨hcoerc, hleak, hop⟩ := active_shell_coercivity_stable_on_ball U H_0 H hU hμ hδ0 hΛ0
    hBH0 hBH_act hDiff hCoerc0 hLeak0 hOp0
  have hpd := active_shell_gram_posDef_and_det U H (by positivity : (0 : ℝ) < (9 / 16 : ℝ) * μ_act) hcoerc
  refine ⟨fun v => ?_, hpd.1, hpd.2, hleak, hop⟩
  have hq : quadForm G_coh v = ((Uᵀ * H)ᵀ *ᵥ v) ⬝ᵥ ((Uᵀ * H)ᵀ *ᵥ v) := by
    unfold quadForm G_coh gram
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hq]; exact hcoerc v

/-- **Phase-II Moving-Frame Loewner Floor Propagation via `unified_two_phase_loewner_cone_corollary`**:
Directly composes `moving_frame_active_gram_boost` into `unified_two_phase_loewner_cone_corollary`
(zero duplicated cone induction or stopping proof!), delivering both per-step `det(1 + η M)^2`
active Gram elevation and exponential `(1 + η γ_G)^{r(t - T₁)} (1 + η γ_D)^{r(t - T₁)}` bilateral
Loewner cone & pairing-determinant propagation. -/
theorem phase_two_moving_frame_loewner_cone_propagation (Act : OrderKJetMotherWavelet)
    {z_2 : ℝ} (hz2 : z_2 ∈ Act.S_active)
    {L r r_samp : ℕ} (m : Fin (L + 1) → ℕ) (T₁ T : ℕ) (hT : T₁ ≤ T)
    (C : ℕ → ∀ l : Fin (L + 1), Matrix (Fin (m l)) (Fin r) ℝ)
    (V : ℕ → ∀ l : Fin L, Matrix (Fin (m l.succ)) (Fin r) ℝ)
    (M_C M_V : ℕ → Fin L → Matrix (Fin r) (Fin r) ℝ)
    (E_C E_V : ℕ → ∀ l : Fin L, Matrix (Fin (m l.succ)) (Fin r) ℝ)
    (z : ℕ → ∀ l : Fin L, Fin r_samp → Fin (m l.succ) → ℝ)
    (K4_phase1 E_l2 : ℕ → Fin L → ℝ) (loss : ℕ → ℝ)
    {η ρ₀ δ_G δ_D θ_out c_step κ_read ε_goal : ℝ} {γ_G γ_D : Fin L → ℝ}
    (hη : 0 ≤ η) (hρ₀ : 0 < ρ₀) (hδG : 0 < δ_G) (hδD : 0 < δ_D)
    (hθ0 : 0 ≤ θ_out) (hθ1 : θ_out < 1) (hc : 0 < c_step) (hκr : 0 ≤ κ_read) (hε : 0 < ε_goal)
    (hγG : ∀ l, 0 ≤ γ_G l) (hγD : ∀ l, 0 ≤ γ_D l)
    (hEigG : ∀ l : Fin L, ∀ v : Fin r → ℝ, δ_G * (v ⬝ᵥ v) ≤ quadForm (gram (C T₁ l.succ)) v)
    (hEigD : ∀ l : Fin L, ∀ v : Fin r → ℝ, δ_D * (v ⬝ᵥ v) ≤ quadForm (gram (V T₁ l)) v)
    (hAlignT1 : ∀ l : Fin L, ρ₀ ≤ grassmannAlign (V T₁ l) (C T₁ l.succ))
    (hMoveC : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L, InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ (δ_G ^ r) (δ_D ^ r) →
      C (t + 1) l.succ = C t l.succ * (1 + η • M_C t l) + E_C t l ∧ pairing (C t l.succ) (E_C t l) = 0 ∧
      ∀ u : Fin r → ℝ, γ_G l * quadForm (gram (C t l.succ)) u ≤ quadForm ((M_C t l)ᵀ * gram (C t l.succ) + gram (C t l.succ) * M_C t l) u)
    (hMoveV : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L, InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ (δ_G ^ r) (δ_D ^ r) →
      V (t + 1) l = V t l * (1 + η • M_V t l) + E_V t l ∧ pairing (V t l) (E_V t l) = 0 ∧
      ∀ u : Fin r → ℝ, γ_D l * quadForm (gram (V t l)) u ≤ quadForm ((M_V t l)ᵀ * gram (V t l) + gram (V t l) * M_V t l) u)
    (hStepAlign : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ (δ_G ^ r) (δ_D ^ r) → ρ₀ ≤ grassmannAlign (V (t + 1) l) (C (t + 1) l.succ))
    (hDescent : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → loss (t + 1) ≤ loss t - c_step * (1 + κ_read) ^ (t - T₁) * (1 - Real.exp (-loss t)) ^ 2) :
    let w_min : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.h); let r_act : ℝ := Act.κ_wave / ((2 : ℝ) ^ Act.k_star * Act.L_σ)
    (∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L, InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ (δ_G ^ r) (δ_D ^ r) →
      ((1 + η • M_C t l).det ≠ 0 → (1 + η • M_C t l).det ^ 2 * (gram (C t l.succ)).det ≤ (gram (C (t + 1) l.succ)).det) ∧
      ((1 + η • M_V t l).det ≠ 0 → (1 + η • M_V t l).det ^ 2 * (gram (V t l)).det ≤ (gram (V (t + 1) l)).det)) ∧
    0 < w_min ∧ 0 < r_act ∧ ∃ r_shift ≤ Act.k_star - 2, let z_c : ℝ := z_2 + ((r_shift : ℝ) + 1) * Act.h
      (∀ t ≤ T₁, ∀ l : Fin L, ∑ a : Fin r_samp, ∑ j : Fin (m l.succ), (z t l a j - z_c) ^ 4 ≤ K4_phase1 t l * (m l.succ : ℝ)) →
      (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L, ∀ u : Fin r → ℝ,
        ∑ i : Fin r, ((outlierPairing (V t l) (C t l.succ) (bulkNeurons (z t l) z_c r_act)).mulVec u i) ^ 2 ≤
          θ_out ^ 2 * ∑ i : Fin r, ((pairing (V t l) (C t l.succ)).mulVec u i) ^ 2) →
      (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L, ∑ a : Fin r_samp, ∑ j : Fin (m l.succ), (z t l a j - z_c) ^ 2 ≤ E_l2 t l) →
      (∀ t ≤ T₁, ∀ l : Fin L, let U₁ := bulkNeurons (z t l) z_c r_act
        ((Finset.univ \ U₁).card : ℝ) ≤ (K4_phase1 t l * (m l.succ : ℝ)) / r_act ^ 4 ∧
          ∀ j ∈ U₁, ∀ a : Fin r_samp, w_min ≤ symSecant Act.σ Act.h (z t l a j)) ∧
      (∀ t, T₁ ≤ t → t ≤ T → (∀ s < t, ε_goal < loss s) → ∀ l : Fin L, let U := bulkNeurons (z t l) z_c r_act
        InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ (δ_G ^ r) (δ_D ^ r) ∧ ((Finset.univ \ U).card : ℝ) ≤ E_l2 t l / r_act ^ 2 ∧
          (1 - θ_out) ^ (2 * r) * ρ₀ * (1 + η * γ_G l) ^ (r * (t - T₁)) * (1 + η * γ_D l) ^ (r * (t - T₁)) * δ_G ^ r * δ_D ^ r ≤
            (pairing (V t l) (C t l.succ) - outlierPairing (V t l) (C t l.succ) U).det ^ 2) ∧
      ((∃ t ≤ T, loss t ≤ ε_goal) ∨ (∀ t ≤ T, ε_goal < loss t) ∧ ratchetDropSum (T - T₁) c_step κ_read ε_goal < loss T₁ - ε_goal) ∧
      (loss T₁ - ε_goal ≤ ratchetDropSum (T - T₁) c_step κ_read ε_goal → ∃ t ≤ T, loss t ≤ ε_goal) := by
  have hStepG : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ (δ_G ^ r) (δ_D ^ r) →
      RelLower (gram (C t l.succ)) (gram (C (t + 1) l.succ)) (1 + η * γ_G l) :=
    fun t ht1 ht2 hlt l hcone =>
      let ⟨hC, hO, hS⟩ := hMoveC t ht1 ht2 hlt l hcone
      ((moving_frame_active_gram_boost _ _ _ _ η hC hO).2.2.2.1 (γ_G l) hη hS).1
  have hStepD : ∀ t, T₁ ≤ t → t < T → ε_goal < loss t → ∀ l : Fin L,
      InBilateralLoewnerCone (V t l) (C t l.succ) ρ₀ (δ_G ^ r) (δ_D ^ r) →
      RelLower (gram (V t l)) (gram (V (t + 1) l)) (1 + η * γ_D l) :=
    fun t ht1 ht2 hlt l hcone =>
      let ⟨hV, hO, hS⟩ := hMoveV t ht1 ht2 hlt l hcone
      ((moving_frame_active_gram_boost _ _ _ _ η hV hO).2.2.2.1 (γ_D l) hη hS).1
  refine ⟨fun t ht1 ht2 hlt l hcone => ⟨fun hdetC => ?_, fun hdetV => ?_⟩,
    unified_two_phase_loewner_cone_corollary Act hz2 m T₁ T hT C V z K4_phase1 E_l2 loss
      hρ₀ hδG hδD hθ0 hθ1 hc hκr hε
      (fun l => mul_nonneg hη (hγG l)) (fun l => mul_nonneg hη (hγD l))
      hEigG hEigD hAlignT1 hStepG hStepD hStepAlign hDescent⟩
  · obtain ⟨hC, hO, _⟩ := hMoveC t ht1 ht2 hlt l hcone
    exact ((moving_frame_active_gram_boost _ _ _ _ η hC hO).2.2.1 hcone.1 hdetC).2
  · obtain ⟨hV, hO, _⟩ := hMoveV t ht1 ht2 hlt l hcone
    exact ((moving_frame_active_gram_boost _ _ _ _ η hV hO).2.2.1 hcone.2.1 hdetV).2

/-! ## Section 3 — Non-Lazy `‖δU‖_F` Lower Bound & Stage-1 / Residual Zero-Cancellation -/

/-- **Zero-Cancellation Between Stage-1 Coherent Shear, Phase-II Shear, and Orthogonal Residual**:
Combining `A_{T_1} - A_0 = U_1 * Qᵀ + Δ_1` (`Δ_1 * Q = 0`) and `A_t - A_{T_1} = δU * Qᵀ + δΔ_res`
(`δΔ_res * Q = 0`) yields exact Pythagoras `frobSq (A_t - A_0) = frobSq (U_1 + δU) + frobSq (Δ_1 + δΔ_res)`,
inner-product isometry `frobInner (U_1 * Qᵀ) (δU * Qᵀ) = frobInner U_1 δU`, and zero cancellation
`frobSq U_1 + frobSq δU + frobSq (Δ_1 + δΔ_res) ≤ frobSq (A_t - A_0)` whenever `0 ≤ frobInner U_1 δU`. -/
theorem two_phase_shear_zero_cancellation {m₁ m₂ r_task : ℕ}
    (A_0 A_T1 A_t Δ_1 δΔ_res : Matrix (Fin m₂) (Fin m₁) ℝ)
    (U_1 δU : Matrix (Fin m₂) (Fin r_task) ℝ) (Q : Matrix (Fin m₁) (Fin r_task) ℝ)
    (hQ : Qᵀ * Q = 1)
    (hstage1 : A_T1 - A_0 = U_1 * Qᵀ + Δ_1) (horth1 : Δ_1 * Q = 0)
    (hstage2 : A_t - A_T1 = δU * Qᵀ + δΔ_res) (horth2 : δΔ_res * Q = 0) :
    A_t - A_0 = (U_1 + δU) * Qᵀ + (Δ_1 + δΔ_res) ∧
    (Δ_1 + δΔ_res) * Q = 0 ∧
    frobSq (A_t - A_0) = frobSq (U_1 + δU) + frobSq (Δ_1 + δΔ_res) ∧
    frobInner (U_1 * Qᵀ) (δU * Qᵀ) = frobInner U_1 δU ∧
    frobSq (U_1 + δU) = frobSq U_1 + 2 * frobInner U_1 δU + frobSq δU ∧
    (0 ≤ frobInner U_1 δU →
      frobSq U_1 + frobSq δU ≤ frobSq (U_1 + δU) ∧
      frobSq U_1 + frobSq δU + frobSq (Δ_1 + δΔ_res) ≤ frobSq (A_t - A_0)) := by
  have htot : A_t - A_0 = (U_1 + δU) * Qᵀ + (Δ_1 + δΔ_res) := by
    have hadd : A_t - A_0 = (A_T1 - A_0) + (A_t - A_T1) := by abel
    rw [hadd, hstage1, hstage2, Matrix.add_mul]; abel
  have horth : (Δ_1 + δΔ_res) * Q = 0 := by rw [Matrix.add_mul, horth1, horth2, add_zero]
  have hPyth := (active_hidden_shear_frob_pythagoras A_0 A_t (Δ_1 + δΔ_res) (U_1 + δU) Q
    hQ htot horth).2.1
  have hexp : frobSq (U_1 + δU) = frobSq U_1 + 2 * frobInner U_1 δU + frobSq δU := by
    simp only [frobSq, frobInner, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨htot, horth, hPyth, frobInner_mul_transpose_orth Q hQ U_1 δU, hexp, fun halign =>
    ⟨by linarith, by linarith⟩⟩

/-- **Non-Lazy `‖δU‖_F` Lower Bound (Coherent Action & Arbitrary-Depth `(L = k + 2)` Logit Movement)**:
Composing `active_hidden_shear_frob_pythagoras`, `mat_mulVec_norm_le_frob`, and
`OrderKJetMotherWavelet.large_step_catapult_ce_attenuation_and_macro_movement`, both coherent
feature movement and arbitrary-depth logit movement on `x = Q *ᵥ c` force `(η, T, m)`-free lower
bounds on `frobSq δU` completely immune to `δΔ_res`. -/
theorem phase_two_nonlazy_coherent_shear_lower_bound (W : OrderKJetMotherWavelet) :
    (∀ {m₁ m₂ r_task : ℕ} (A_T1 A_t δΔ_res : Matrix (Fin m₂) (Fin m₁) ℝ)
      (δU : Matrix (Fin m₂) (Fin r_task) ℝ) (Q : Matrix (Fin m₁) (Fin r_task) ℝ)
      (c : Fin r_task → ℝ) {R_c Δ_feat : ℝ},
      Qᵀ * Q = 1 → A_t - A_T1 = δU * Qᵀ + δΔ_res → δΔ_res * Q = 0 →
      0 < R_c → 0 ≤ Δ_feat → vecNorm c ≤ R_c →
      Δ_feat ≤ vecNorm ((A_t - A_T1) *ᵥ (Q *ᵥ c)) →
      (A_t - A_T1) *ᵥ (Q *ᵥ c) = δU *ᵥ c ∧ Δ_feat / R_c ≤ Real.sqrt (frobSq δU) ∧
      (Δ_feat / R_c) ^ 2 ≤ frobSq δU ∧ (Δ_feat / R_c) ^ 2 ≤ frobSq (A_t - A_T1)) ∧
    (∀ {d m r_task k : ℕ} (z_2 : ℝ) (W₁_T1 W₁_t δΔ_res : Matrix (Fin m) (Fin d) ℝ)
      (δU : Matrix (Fin m) (Fin r_task) ℝ) (Q : Matrix (Fin d) (Fin r_task) ℝ)
      (W_hid : Fin (k + 1) → Matrix (Fin m) (Fin m) ℝ) (w_out : Fin m → ℝ) (b_out : ℝ)
      (c : Fin r_task → ℝ) {B_op B_out R_x Δ_logit : ℝ},
      Qᵀ * Q = 1 → W₁_t - W₁_T1 = δU * Qᵀ + δΔ_res → δΔ_res * Q = 0 →
      0 < B_op → 0 < B_out → 0 < R_x → 0 < Δ_logit →
      (∀ l : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm (W_hid l *ᵥ v) ≤ B_op * vecNorm v) →
      vecNorm w_out ≤ B_out → vecNorm c ≤ R_x →
      Δ_logit ≤ |evalM2MLP W.σ (fullBareStack z_2 W₁_t W_hid) w_out b_out (Q *ᵥ c) -
                  evalM2MLP W.σ (fullBareStack z_2 W₁_T1 W_hid) w_out b_out (Q *ᵥ c)| →
      let C_lip : ℝ := B_out * W.L_σ * (W.L_σ * B_op) ^ (k + 1) * R_x
      0 < (Δ_logit / C_lip) ^ 2 ∧ (Δ_logit / C_lip) ^ 2 ≤ frobSq δU ∧
      (Δ_logit / C_lip) ^ 2 ≤ frobSq (W₁_t - W₁_T1)) := by
  refine ⟨?_, ?_⟩
  · intro m₁ m₂ r_task A_T1 A_t δΔ_res δU Q c R_c Δ_feat hQ hsplit horth hRc hΔ hc hact
    have hPyth := active_hidden_shear_frob_pythagoras A_T1 A_t δΔ_res δU Q hQ hsplit horth
    have hmul : (A_t - A_T1) *ᵥ (Q *ᵥ c) = δU *ᵥ c := by rw [Matrix.mulVec_mulVec, hPyth.2.2.1]
    have hle : Δ_feat ≤ Real.sqrt (frobSq δU) * R_c := by
      rw [hmul] at hact
      exact hact.trans ((mat_mulVec_norm_le_frob δU c).trans
        (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)))
    have hdiv : Δ_feat / R_c ≤ Real.sqrt (frobSq δU) := (div_le_iff₀ hRc).mpr hle
    have hsq : (Δ_feat / R_c) ^ 2 ≤ frobSq δU :=
      (pow_le_pow_left₀ (div_nonneg hΔ hRc.le) hdiv 2).trans_eq (Real.sq_sqrt (frobSq_nonneg δU))
    exact ⟨hmul, hdiv, hsq, hsq.trans hPyth.2.2.2.2.1.1⟩
  · intro d m r_task k z_2 W₁_T1 W₁_t δΔ_res δU Q W_hid w_out b_out c B_op B_out R_x Δ_logit
      hQ hsplit horth hBop hBout hRx hΔ hop hw_out hc hdiff C_lip
    have hPyth := active_hidden_shear_frob_pythagoras W₁_T1 W₁_t δΔ_res δU Q hQ hsplit horth
    have hWt_eq : W₁_t *ᵥ (Q *ᵥ c) = (W₁_T1 + δU * Qᵀ) *ᵥ (Q *ᵥ c) := by
      have h1 : W₁_t = W₁_T1 + δU * Qᵀ + δΔ_res := by
        rw [← add_sub_cancel W₁_T1 W₁_t, add_comm W₁_T1, hsplit]; abel
      have h0 : δΔ_res *ᵥ (Q *ᵥ c) = 0 := by rw [Matrix.mulVec_mulVec, horth, Matrix.zero_mulVec]
      rw [h1, Matrix.add_mulVec, h0, add_zero]
    have heval_eq :
        evalM2MLP W.σ (fullBareStack z_2 W₁_t W_hid) w_out b_out (Q *ᵥ c) =
        evalM2MLP W.σ (fullBareStack z_2 (W₁_T1 + δU * Qᵀ) W_hid) w_out b_out (Q *ᵥ c) := by
      simp [evalM2MLP, fullBareStack, evalM2Hidden, hWt_eq]
    have hQc_norm : vecNorm (Q *ᵥ c) ≤ R_x := by
      have hsq : vecNormSq (Q *ᵥ c) = vecNormSq c := by
        have hdot : (Q *ᵥ c) ⬝ᵥ (Q *ᵥ c) = c ⬝ᵥ c := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
        simpa [vecNormSq, dotProduct, sq] using hdot
      unfold vecNorm; rw [hsq]; exact hc
    rw [heval_eq] at hdiff
    have hcat := (large_step_catapult_ce_attenuation_and_macro_movement W).2.2
      z_2 W₁_T1 (W₁_T1 + δU * Qᵀ) W_hid w_out b_out (Q *ᵥ c) hBop hBout hRx hΔ hop hw_out hQc_norm hdiff
    rw [add_sub_cancel_left, frobSq_mul_transpose_orth Q hQ δU] at hcat
    exact ⟨hcat.1, hcat.2, hcat.2.trans hPyth.2.2.2.2.1.1⟩

/-- **Active-Bulk Unsaturation for Combined Two-Phase Coherent Shear** (direct composition with
`OrderKJetMotherWavelet.low_rank_valley_shear_decouples_t_ge_one`). -/
theorem two_phase_combined_shear_active_bulk_unsaturation
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {m r_task : ℕ} (hm : 0 < m)
    (A_0 A_T1 A_t Δ_1 δΔ_res : Matrix (Fin m) (Fin m) ℝ)
    (U_1 δU Q : Matrix (Fin m) (Fin r_task) ℝ)
    {σ B_res B_h B_val ρ_out : ℝ} (hBres : 0 ≤ B_res) (hBh : 0 ≤ B_h)
    (hop : ∀ u : Fin m → ℝ, vecNorm (A_0 *ᵥ u) ≤ 4 * σ * vecNorm u) (hQ : Qᵀ * Q = 1)
    (hstage1 : A_T1 - A_0 = U_1 * Qᵀ + Δ_1) (hstage2 : A_t - A_T1 = δU * Qᵀ + δΔ_res)
    (hres : frobSq (Δ_1 + δΔ_res) ≤ B_res ^ 2) :
    let w_min : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act : ℝ := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    (∀ v_perp : Fin m → ℝ, Qᵀ *ᵥ v_perp = 0 →
      ((U_1 + δU) * Qᵀ) *ᵥ v_perp = 0 ∧
        vecNorm (A_t *ᵥ v_perp - A_0 *ᵥ v_perp) ≤ B_res * vecNorm v_perp) ∧
    (∃ r ≤ W.k_star - 2,
      let z_2 : ℝ := z_star + ((r : ℝ) + 1) * W.h
      0 < w_min ∧ 0 < r_act ∧
      ∀ h_prev : Fin m → ℝ, vecNormSq h_prev ≤ (m : ℝ) * B_h ^ 2 → vecNorm (Qᵀ *ᵥ h_prev) ≤ B_val →
        (((4 * σ + B_res) * B_h + Real.sqrt (frobSq (U_1 + δU)) * B_val / Real.sqrt (m : ℝ)) / r_act) ^ 2 ≤ ρ_out →
        let z : Fin m → ℝ := fun i => (A_t *ᵥ h_prev) i + z_2
        let U_act : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => |z i - z_2| ≤ r_act)
        (1 - ρ_out) * (m : ℝ) ≤ (U_act.card : ℝ) ∧
        (∀ i ∈ U_act, w_min ≤ symSecant W.σ W.h (z i)) ∧
        w_min * (1 - ρ_out) ≤ (1 / (m : ℝ)) * ∑ i : Fin m, symSecant W.σ W.h (z i)) := by
  have hAt : A_t = A_0 + (U_1 + δU) * Qᵀ + (Δ_1 + δΔ_res) := by
    have hadd : A_t - A_0 = (A_T1 - A_0) + (A_t - A_T1) := by abel
    rw [hstage1, hstage2] at hadd
    rw [← add_sub_cancel A_0 A_t, add_comm A_0, hadd, Matrix.add_mul]; abel
  have hdec := low_rank_valley_shear_decouples_t_ge_one W hz_star hm A_0 (Δ_1 + δΔ_res)
    (U_1 + δU) Q (B_h := B_h) (B_val := B_val) (ρ_out := ρ_out) hBres hBh hop hQ hres
  rw [← hAt] at hdec; exact ⟨hdec.1, hdec.2.1⟩

/-! ## Section 4 — Phase-II Active-Block Schur Promotion & Rational Loewner Floor -/

/-- **Phase-II Active-Block Schur Promotion**: given `C` (`μ_C • 1 ⪯ gram C`) and `F` with residual
`F_perp := orthoFine C F` (`μ_F • 1 ⪯ gram F_perp`, `0 < μ_C`, `0 < μ_F`), `[C, F]` yields
`det G = det(gram C) · det(gram F_perp) > 0` (≥ `μ_C ^ r_C * μ_F ^ r_F`), `G.PosDef`, and rational
Loewner floor `μ_next = det G / Tr(G)^(r_C + r_F - 1) > 0` (via `posDef_rational_floor`). -/
theorem schur_promote_active_block_phase_two {m r_C r_F : ℕ}
    (C : Matrix (Fin m) (Fin r_C) ℝ) (F : Matrix (Fin m) (Fin r_F) ℝ) {μ_C μ_F : ℝ}
    (hμC : 0 < μ_C) (hμF : 0 < μ_F)
    (hFloorC : ∀ u : Fin r_C → ℝ, μ_C * (u ⬝ᵥ u) ≤ quadForm (gram C) u)
    (hFloorF : ∀ v : Fin r_F → ℝ, μ_F * (v ⬝ᵥ v) ≤ quadForm (gram (orthoFine C F)) v) :
    let F_perp := orthoFine C F
    let G := gram (blockCols C F)
    let μ_next : ℝ := G.det / G.trace ^ (r_C + r_F - 1)
    G.det = (gram C).det * (gram F_perp).det ∧ 0 < G.det ∧
    μ_C ^ r_C * μ_F ^ r_F ≤ G.det ∧ G.PosDef ∧ 0 < μ_next ∧
    (∀ w : Fin r_C ⊕ Fin r_F → ℝ, μ_next * (w ⬝ᵥ w) ≤ quadForm G w) := by
  intro F_perp G μ_next
  have hfl_info : ∀ {r : ℕ} {X : Matrix (Fin m) (Fin r) ℝ} {μ : ℝ}, 0 < μ →
      (∀ u : Fin r → ℝ, μ * (u ⬝ᵥ u) ≤ quadForm (gram X) u) →
      (gram X).PosDef ∧ μ ^ r ≤ (gram X).det := fun {r} {X} {μ} hμ hfl => by
    have h1 : (1 : Matrix (Fin r) (Fin r) ℝ).PosDef :=
      posDef_of_quad_pos (Matrix.isHermitian_iff_isSymm.mpr (by simp [Matrix.IsSymm])) fun u hu => by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
        simpa [dotProduct] using Finset.sum_pos' (fun j _ => mul_self_nonneg (u j))
          ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    have hrel : RelLower (1 : Matrix (Fin r) (Fin r) ℝ) (gram X) μ :=
      fun u => by simpa [quadForm] using hfl u
    exact ⟨relLower_posDef h1 (gram_isHermitian X) hμ hrel,
      by simpa using relLower_det_transfer h1 (gram_isHermitian X) hμ.le hrel⟩
  obtain ⟨hGC, hDetC⟩ := hfl_info hμC hFloorC
  obtain ⟨hGF, hDetF⟩ := hfl_info hμF hFloorF
  obtain ⟨_, hGram, _, hPD_iff⟩ := orthoFine_orthog_and_gram C F hGC
  have hG_pd : G.PosDef := hPD_iff.mp (hGram ▸ hGF)
  have hDetEq : G.det = (gram C).det * (gram F_perp).det := by
    rw [(block_gram_det_eq_mul_schurFine C F hGC).2, ← hGram]
  refine ⟨hDetEq, hDetEq ▸ mul_pos (posDef_det_gt_zero hGC) (posDef_det_gt_zero hGF),
    hDetEq ▸ mul_le_mul hDetC hDetF (pow_nonneg hμF.le r_F) (posDef_det_gt_zero hGC).le, hG_pd, ?_⟩
  rcases Nat.eq_zero_or_pos (r_C + r_F) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : r_C = 0 ∧ r_F = 0 := by omega
    refine ⟨by simp [μ_next, Matrix.det_isEmpty], fun w => ?_⟩
    have hw : w = 0 := funext fun s => s.elim Fin.elim0 Fin.elim0
    simp [hw, quadForm]
  · let e : Fin r_C ⊕ Fin r_F ≃ Fin (r_C + r_F) := finSumFinEquiv
    let G_fin : Matrix (Fin (r_C + r_F)) (Fin (r_C + r_F)) ℝ := Matrix.reindex e e G
    have hDet_fin : G_fin.det = G.det := Matrix.det_reindex_self e G
    have hTr_fin : G_fin.trace = G.trace := by
      simp only [Matrix.trace, Matrix.diag, G_fin, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact e.symm.sum_comp fun s => G s s
    have hQuad_fin : ∀ v, v ⬝ᵥ (G_fin *ᵥ v) = (v ∘ e) ⬝ᵥ (G *ᵥ (v ∘ e)) := fun v => by
      simp only [dotProduct, Matrix.mulVec, G_fin, Matrix.reindex_apply, Matrix.submatrix_apply,
        Function.comp_apply]
      exact Fintype.sum_equiv e.symm _ _ fun k => by
        simp only [Equiv.apply_symm_apply]
        congr 1
        exact Fintype.sum_equiv e.symm _ _ fun _ => by simp only [Equiv.apply_symm_apply]
    have hDot_fin : ∀ w : Fin r_C ⊕ Fin r_F → ℝ, (w ∘ e.symm) ⬝ᵥ (w ∘ e.symm) = w ⬝ᵥ w :=
      fun w => by
        simp only [dotProduct, Function.comp_apply]
        exact e.symm.sum_comp fun s => w s * w s
    have hGs : Gᵀ = G := Matrix.isHermitian_iff_isSymm.mp hG_pd.isHermitian
    have hG_fin_pd : G_fin.PosDef := posDef_of_quad_pos
      (Matrix.isHermitian_iff_isSymm.mpr <| by
        ext i j
        simp only [Matrix.transpose_apply, G_fin, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact congrFun (congrFun hGs (e.symm i)) (e.symm j)) fun v hv => by
      have hve : v ∘ e ≠ 0 := fun h0 => hv <| funext fun k => by
        simpa using congrFun h0 (e.symm k)
      rw [hQuad_fin v]
      simpa [star_trivial] using hG_pd.dotProduct_mulVec_pos hve
    obtain ⟨hμp, hfl⟩ := posDef_rational_floor hpos hG_fin_pd
    have hμ_eq : G_fin.det / G_fin.trace ^ (r_C + r_F - 1) = μ_next := by
      rw [hDet_fin, hTr_fin]
    rw [hμ_eq] at hμp hfl
    refine ⟨hμp, fun w => ?_⟩
    have hw := hfl (w ∘ e.symm)
    rw [hDot_fin w, hQuad_fin (w ∘ e.symm)] at hw
    simpa [quadForm, Function.comp_def] using hw

end
end Paper.Chapters.Ch15_SpacetimeRatchetClosure.ActiveHiddenShearPhaseTwo
