module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
public import Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
public import Paper.Library.Common.LinearAlgebra
public import Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
public import Paper.Library.CoherentFitting.SpacetimeClosure.Core.LogitSpaceCELossBounds
public import Paper.Chapters.Ch13_BilateralConesBregmanQuenching.BregmanSelfQuenching
public import Paper.Chapters.AppA_SupportingLemmas.BaseSimplicityMinibatch
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BregmanCELoewnerCone

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.IgnitedShellClosure`

Direct ignited-shell readout wiring of Chapter 13 (`universal_bregman_simplicity_stopping_dichotomy`)
and Lemma A.21(1) (`simplicity_bias_finite_horizon_dichotomy`) on the actual ignited Phase-II feature
matrix `H_raw A_T1`, labels `y_tr`, step size `η_out`, and goal `ε_goal`.
-/

@[expose] public section
namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

open Matrix
open scoped BigOperators Matrix Classical RealInnerProductSpace
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses
open Paper.Definition.TrainingAxioms.T2_BregmanMarginLoss
open Paper.Library.Common.LinearAlgebra (frobSq)
open Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity (frobInner)
open Paper.Library.CoherentFitting.SpacetimeClosure.Core.JetBaseSimplicityClosure
  (logitProb_pos logitProb_sum_one baseResidual_normSq_le_two_div IsJetAdjoint
    discreteTwoJetDefect jetMetric1 jetMetric1_quad_eq_norm_sq)
open Paper.Chapters.Ch13_BilateralConesBregmanQuenching.BregmanSelfQuenching
  (universal_bregman_simplicity_stopping_dichotomy)
open Paper.Chapters.AppA_SupportingLemmas.BaseSimplicityMinibatch
  (simplicity_bias_finite_horizon_dichotomy)

noncomputable section
set_option autoImplicit false

/-- **Direct Ignited-Shell Readout Wiring of Ch. 13 (`universal_bregman_simplicity_stopping_dichotomy`)
and Lemma A.21(1) (`simplicity_bias_finite_horizon_dichotomy`)**:
Instantiates BOTH theorems directly on the actual ignited Phase-II feature matrix `H_raw A_T1`,
actual labels `y_tr`, actual step size `η_out`, and actual goal `ε_goal` (zero dummy types `E`!),
with exact `K₂ = 0` discrete 2-jet defect and exact nullspace simplicity-bias invariance! -/
theorem ignited_shell_readout_bregman_and_simplicity_closure
    {N C m_L r_task : ℕ} (hN : 1 ≤ N) (hC : 2 ≤ C)
    (y_tr : Fin N → Fin C) (U : Matrix (Fin N) (Fin r_task) ℝ)
    (H_raw_T1 : Matrix (Fin N) (Fin m_L) ℝ) (W_T1 : Matrix (Fin m_L) (Fin C) ℝ)
    {η_out μ_act δ_0 Λ_0 c_U θ_leak ε_goal c_sub : ℝ}
    (hU : Uᵀ * U = 1) (hη_pos : 0 < η_out)
    (hμ : 0 < μ_act) (_hδ0 : 0 ≤ δ_0) (hΛ0 : 0 < Λ_0)
    (hcU : 0 < c_U) (hθ0 : 0 ≤ θ_leak) (hθ1 : θ_leak < 1)
    (hε : 0 < ε_goal) (hcsub : 0 < c_sub)
    (hCoerc : ∀ v : Fin r_task → ℝ,
      μ_act * (v ⬝ᵥ v) ≤ ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw_T1))ᵀ *ᵥ v) ⬝ᵥ
        ((Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw_T1))ᵀ *ᵥ v))
    (hLeak : ∀ Z : Matrix (Fin N) (Fin C) ℝ,
      frobSq ((((1 / Real.sqrt (N : ℝ)) • H_raw_T1) -
        U * (Uᵀ * ((1 / Real.sqrt (N : ℝ)) • H_raw_T1)))ᵀ * Z) ≤ δ_0 ^ 2 * frobSq Z)
    (hOp : ∀ G : Matrix (Fin m_L) (Fin C) ℝ,
      frobSq (((1 / Real.sqrt (N : ℝ)) • H_raw_T1) * G) ≤ Λ_0 ^ 2 * frobSq G)
    (hLeakCap_sub : δ_0 ^ 2 * 2 ≤ θ_leak ^ 2 * (μ_act * c_U))
    (hLeakCap_a21 : δ_0 ^ 2 ≤ θ_leak ^ 2 * (μ_act * c_sub))
    (hη_curv : η_out * (2 * Λ_0 ^ 2) ≤ 1)
    (hη_a21 : η_out * Λ_0 ^ 2 ≤ 1 / 8)
    (T_ro T_a21 : ℕ)
    (hSub_ro : ∀ W_m : Matrix (Fin m_L) (Fin C) ℝ,
      ε_goal < empiricalCELoss (fun i c => (H_raw_T1 * W_m) i c) y_tr →
      c_U ≤ frobSq (Uᵀ * Matrix.of fun i c =>
        Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw_T1 * W_m) i' c')) y_tr i c) ∧
      c_sub * frobSq (Matrix.of fun i c =>
        Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw_T1 * W_m) i' c')) y_tr i c) ≤
        frobSq (Uᵀ * Matrix.of fun i c =>
          Real.sqrt (N : ℝ) * baseResidual (logitProb (fun i' c' => (H_raw_T1 * W_m) i' c')) y_tr i c)) :
    let step_ro : Matrix (Fin m_L) (Fin C) ℝ → Matrix (Fin m_L) (Fin C) ℝ := fun W_m =>
      W_m - η_out • (H_raw_T1ᵀ * Matrix.of fun i c =>
        baseResidual (logitProb (fun i' c' => (H_raw_T1 * W_m) i' c')) y_tr i c)
    let W_ro : ℕ → Matrix (Fin m_L) (Fin C) ℝ := fun s => Nat.rec W_T1 (fun _ W_m => step_ro W_m) s
    let c_act_ro := (1 - θ_leak) ^ 2 * μ_act * c_U
    let μ_a21 := (1 - θ_leak) ^ 2 * μ_act * c_sub * (N : ℝ)
    -- (1) Ch. 13 (`universal_bregman_simplicity_stopping_dichotomy`) on `W_ro`: arrival + exact nullspace invariance
    ((empiricalCELoss (fun i c => (H_raw_T1 * W_T1) i c) y_tr - ε_goal ≤ (T_ro : ℝ) * ((η_out / 8) * c_act_ro) →
        ∃ s ≤ T_ro, empiricalCELoss (fun i c => (H_raw_T1 * W_ro s) i c) y_tr ≤ ε_goal) ∧
      (∀ (V : Matrix (Fin m_L) (Fin C) ℝ) (s : ℕ), s < T_ro →
        ε_goal < empiricalCELoss (fun i c => (H_raw_T1 * W_ro s) i c) y_tr →
        H_raw_T1 * V = 0 → frobInner V (W_ro (s + 1)) = frobInner V (W_ro s))) ∧
    -- (2) Lemma A.21(1) (`simplicity_bias_finite_horizon_dichotomy`) on `W_ro`
    (empiricalCELoss (fun i c => (H_raw_T1 * W_T1) i c) y_tr - ε_goal <
        (T_a21 : ℝ) * (((η_out * μ_a21 * (C : ℝ)) / (2 * (N : ℝ) ^ 2 * ((C : ℝ) - 1))) *
          (1 - Real.exp (-ε_goal)) ^ 2) →
      ∃ s ≤ T_a21, empiricalCELoss (fun i c => (H_raw_T1 * W_ro s) i c) y_tr ≤ ε_goal) := by
  intro step_ro W_ro c_act_ro μ_a21
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  let H_emp : Matrix (Fin N) (Fin m_L) ℝ := (1 / Real.sqrt (N : ℝ)) • H_raw_T1
  -- (1) Ch. 13 `universal_bregman_simplicity_stopping_dichotomy`
  let B_ce := empiricalCEBregmanLoss hN hC y_tr
  let toVec : Matrix (Fin m_L) (Fin C) ℝ → (Fin m_L × Fin C → ℝ) := fun M jc => M jc.1 jc.2
  let ofVec : (Fin m_L × Fin C → ℝ) → Matrix (Fin m_L) (Fin C) ℝ := fun v => Matrix.of fun j c => v (j, c)
  let Φ_ro : (Fin m_L × Fin C → ℝ) → (Fin N × Fin C → ℝ) := fun w ic => (H_emp * ofVec w) ic.1 ic.2
  let J_ro : (Fin m_L × Fin C → ℝ) → (Fin m_L × Fin C → ℝ) → (Fin N × Fin C → ℝ) := fun _ v => Φ_ro v
  let Jstar_ro : (Fin m_L × Fin C → ℝ) → (Fin N × Fin C → ℝ) → (Fin m_L × Fin C → ℝ) :=
    fun _ r jc => (H_empᵀ * Matrix.of fun i c => r (i, c)) jc.1 jc.2
  have hadj_ro : ∀ (ϑ v : Fin m_L × Fin C → ℝ) (w : Fin N × Fin C → ℝ),
      dotProduct (J_ro ϑ v) w = dotProduct v (Jstar_ro ϑ w) := fun _ v w => by
    unfold dotProduct J_ro Jstar_ro Φ_ro ofVec
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    calc ∑ i : Fin N, ∑ c : Fin C, ∑ j : Fin m_L, H_emp i j * v (j, c) * w (i, c)
        = ∑ i : Fin N, ∑ j : Fin m_L, ∑ c : Fin C, H_emp i j * v (j, c) * w (i, c) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin m_L, ∑ i : Fin N, ∑ c : Fin C, H_emp i j * v (j, c) * w (i, c) := Finset.sum_comm
      _ = ∑ j : Fin m_L, ∑ c : Fin C, ∑ i : Fin N, v (j, c) * (H_emp i j * w (i, c)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hloss_vec : ∀ W_m : Matrix (Fin m_L) (Fin C) ℝ,
      B_ce.loss (Φ_ro (toVec W_m)) = empiricalCELoss (fun i c => (H_raw_T1 * W_m) i c) y_tr := fun W_m => by
    change empiricalCELoss (fun i c => Real.sqrt (N : ℝ) * (H_emp * W_m) i c) y_tr =
      empiricalCELoss (fun i c => (H_raw_T1 * W_m) i c) y_tr
    congr 1
    ext i c
    dsimp [H_emp]
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    field_simp [hsqN]
  have hgrad_vec : ∀ W_m : Matrix (Fin m_L) (Fin C) ℝ,
      Jstar_ro (toVec W_m) (B_ce.grad (Φ_ro (toVec W_m))) =
        toVec (H_raw_T1ᵀ * Matrix.of fun i c =>
          baseResidual (logitProb (fun i' c' => (H_raw_T1 * W_m) i' c')) y_tr i c) := fun W_m => by
    have hsc : (fun i' c' => Real.sqrt (N : ℝ) * (H_emp * W_m) i' c') =
        (fun i' c' => (H_raw_T1 * W_m) i' c') := by
      ext i' c'
      dsimp [H_emp]
      rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      field_simp [hsqN]
    ext ⟨j, c⟩
    change (H_empᵀ * Matrix.of fun i c' => Real.sqrt (N : ℝ) *
      baseResidual (logitProb (fun i' c'' => Real.sqrt (N : ℝ) * (H_emp * W_m) i' c'')) y_tr i c') j c =
      (H_raw_T1ᵀ * Matrix.of fun i c' =>
        baseResidual (logitProb (fun i' c'' => (H_raw_T1 * W_m) i' c'')) y_tr i c') j c
    rw [hsc]
    let F : LogitSpace N C := fun i' c'' => (H_raw_T1 * W_m) i' c''
    change (H_empᵀ * Matrix.of fun i c' => Real.sqrt (N : ℝ) * baseResidual (logitProb F) y_tr i c') j c =
      (H_raw_T1ᵀ * Matrix.of fun i c' => baseResidual (logitProb F) y_tr i c') j c
    simp only [H_emp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hsqN]
  have hΦ_lin : ∀ v w : Fin m_L × Fin C → ℝ, ∀ a : ℝ, Φ_ro (v - a • w) = Φ_ro v - a • Φ_ro w := fun v w a => by
    ext ⟨i, c⟩
    dsimp [Φ_ro, ofVec]
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hc_act_ro_pos : 0 < c_act_ro := by
    have h1 : 0 < (1 - θ_leak) ^ 2 := sq_pos_of_pos (sub_pos.mpr hθ1)
    dsimp [c_act_ro]
    positivity
  have hCh13 := universal_bregman_simplicity_stopping_dichotomy B_ce Φ_ro J_ro Jstar_ro
    (fun s => toVec (W_ro s)) T_ro (η := η_out) (Λ_1 := Λ_0 ^ 2) (c_act := c_act_ro) (ε_goal := ε_goal)
    hη_pos (sq_pos_of_pos hΛ0) hc_act_ro_pos hε hη_curv hadj_ro (fun s _ hloss_s => by
      have hloss_s' : ε_goal < empiricalCELoss (fun i c => (H_raw_T1 * W_ro s) i c) y_tr := by
        rwa [hloss_vec] at hloss_s
      have hsucc : toVec (W_ro (s + 1)) =
          toVec (W_ro s) - η_out • Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s)))) := by
        rw [hgrad_vec]
        ext ⟨j, c⟩
        rfl
      have hr0 : Φ_ro (toVec (W_ro (s + 1))) - Φ_ro (toVec (W_ro s)) +
          η_out • J_ro (toVec (W_ro s)) (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s))))) = 0 := by
        rw [hsucc, hΦ_lin]
        dsimp [J_ro]
        abel
      have hop_s : dotProduct (J_ro (toVec (W_ro s)) (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s))))))
          (J_ro (toVec (W_ro s)) (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s)))))) ≤
          Λ_0 ^ 2 * dotProduct (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s)))))
            (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s))))) := by
        let G : Matrix (Fin m_L) (Fin C) ℝ := ofVec (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s)))))
        have h1 : frobSq (H_emp * G) ≤ Λ_0 ^ 2 * frobSq G := hOp G
        have hl : dotProduct (J_ro (toVec (W_ro s)) (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s))))))
            (J_ro (toVec (W_ro s)) (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s)))))) = frobSq (H_emp * G) := by
          change ∑ ic : Fin N × Fin C, (H_emp * G) ic.1 ic.2 * (H_emp * G) ic.1 ic.2 = frobSq (H_emp * G)
          unfold frobSq
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
        have hr : dotProduct (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s)))))
            (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s))))) = frobSq G := by
          change ∑ jc : Fin m_L × Fin C, G jc.1 jc.2 * G jc.1 jc.2 = frobSq G
          unfold frobSq
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
        rw [hl, hr]
        exact h1
      have hcoerc_s : c_act_ro ≤ dotProduct (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s)))))
          (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s))))) := by
        let R_emp : Matrix (Fin N) (Fin C) ℝ :=
          Matrix.of fun i c => Real.sqrt (N : ℝ) *
            baseResidual (logitProb (fun i' c' => (H_raw_T1 * W_ro s) i' c')) y_tr i c
        have hPyth := Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity.active_laplacian_pythagorean_energy_floor
          U R_emp hU
        have hcU_s : c_U ≤ frobSq (Uᵀ * R_emp) := (hSub_ro (W_ro s) hloss_s').1
        have hRes2 : frobSq R_emp ≤ 2 := by
          have hC1 : 1 ≤ C := by omega
          have h2 := baseResidual_normSq_le_two_div hN hC
            (logitProb (fun i' c' => (H_raw_T1 * W_ro s) i' c')) y_tr
            (fun i c => (logitProb_pos hC1 _ i c).le) (logitProb_sum_one hC1 _)
          have hnorm : frobSq R_emp = (N : ℝ) * baseNormSq
              (baseResidual (logitProb (fun i' c' => (H_raw_T1 * W_ro s) i' c')) y_tr) := by
            unfold frobSq baseNormSq R_emp
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [Matrix.of_apply, mul_pow, Real.sq_sqrt hN_pos.le]
          rw [hnorm]
          exact (mul_le_mul_of_nonneg_left h2 hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
        have hTail2 : frobSq (R_emp - U * (Uᵀ * R_emp)) ≤ 2 := by
          have hnn : 0 ≤ frobSq (Uᵀ * R_emp) :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith only [hPyth.1, hRes2, hnn]
        have hGap : frobSq (R_emp - U * (Uᵀ * R_emp)) < frobSq R_emp := by
          linarith only [hPyth.1, hcU_s, hcU]
        have hdiff_s : c_U ≤ frobSq R_emp - frobSq (R_emp - U * (Uᵀ * R_emp)) := by
          linarith only [hPyth.1, hcU_s]
        have hLC : δ_0 ^ 2 * frobSq (R_emp - U * (Uᵀ * R_emp)) ≤
            θ_leak ^ 2 * (μ_act * (frobSq R_emp - frobSq (R_emp - U * (Uᵀ * R_emp)))) := by
          have h1 : δ_0 ^ 2 * frobSq (R_emp - U * (Uᵀ * R_emp)) ≤ δ_0 ^ 2 * 2 :=
            mul_le_mul_of_nonneg_left hTail2 (sq_nonneg _)
          have h2 : θ_leak ^ 2 * (μ_act * c_U) ≤
              θ_leak ^ 2 * (μ_act * (frobSq R_emp - frobSq (R_emp - U * (Uᵀ * R_emp)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_s hμ.le) (sq_nonneg _)
          exact h1.trans (hLeakCap_sub.trans h2)
        have hfl := (Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity.active_shell_coercivity_gradient_floor
          U H_emp R_emp hU hμ.le hCoerc le_rfl le_rfl).2.2.2 hθ0 hθ1.le hLeak hLC
        have hdot_eq : dotProduct (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s)))))
            (Jstar_ro (toVec (W_ro s)) (B_ce.grad (Φ_ro (toVec (W_ro s))))) = frobSq (H_empᵀ * R_emp) := by
          rw [hgrad_vec]
          have hHT : H_empᵀ * R_emp = H_raw_T1ᵀ * Matrix.of fun i c =>
              baseResidual (logitProb (fun i' c' => (H_raw_T1 * W_ro s) i' c')) y_tr i c := by
            ext j c
            simp only [H_emp, R_emp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
              Matrix.of_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            field_simp [hsqN]
          rw [hHT]
          unfold dotProduct frobSq toVec
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
        rw [hdot_eq]
        have hmono : c_act_ro ≤ (1 - θ_leak) ^ 2 * μ_act * (frobSq R_emp - frobSq (R_emp - U * (Uᵀ * R_emp))) := by
          dsimp [c_act_ro]
          exact mul_le_mul_of_nonneg_left hdiff_s (mul_nonneg (sq_nonneg _) hμ.le)
        exact hmono.trans hfl
      refine ⟨hsucc, hop_s, ?_, ?_, hcoerc_s⟩
      · rw [hr0, dotProduct_zero, abs_zero]
        exact mul_nonneg (by positivity) (by linarith only [hcoerc_s, hc_act_ro_pos])
      · rw [hr0, dotProduct_zero, mul_zero]
        exact mul_nonneg (by positivity) (by linarith only [hcoerc_s, hc_act_ro_pos])
    )
  -- (2) Lemma A.21(1) (`simplicity_bias_finite_horizon_dichotomy`) on `E := EuclideanSpace ℝ (Fin m_L × Fin C)`
  let E := EuclideanSpace ℝ (Fin m_L × Fin C)
  let toE : Matrix (Fin m_L) (Fin C) ℝ → E := fun M => WithLp.toLp 2 (toVec M)
  let ofE : E → Matrix (Fin m_L) (Fin C) ℝ := fun u => Matrix.of fun j c => u.ofLp (j, c)
  let J_lin : E →ₗ[ℝ] LogitSpace N C :=
    { toFun := fun u i c => (H_raw_T1 * ofE u) i c
      map_add' := fun u v => by
        ext i c
        change (H_raw_T1 * ofE (u + v)) i c = (H_raw_T1 * ofE u) i c + (H_raw_T1 * ofE v) i c
        have hadd : ofE (u + v) = ofE u + ofE v := by ext j c'; rfl
        rw [hadd, Matrix.mul_add, Matrix.add_apply]
      map_smul' := fun a u => by
        ext i c
        change (H_raw_T1 * ofE (a • u)) i c = a * (H_raw_T1 * ofE u) i c
        have hsm : ofE (a • u) = a • ofE u := by ext j c'; rfl
        rw [hsm, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] }
  let Jstar_lin : LogitSpace N C →ₗ[ℝ] E :=
    { toFun := fun R => toE (H_raw_T1ᵀ * Matrix.of R)
      map_add' := fun R₁ R₂ => by
        ext ⟨j, c⟩
        change (H_raw_T1ᵀ * Matrix.of (R₁ + R₂)) j c =
          (H_raw_T1ᵀ * Matrix.of R₁) j c + (H_raw_T1ᵀ * Matrix.of R₂) j c
        have hadd : Matrix.of (R₁ + R₂) = Matrix.of R₁ + Matrix.of R₂ := by ext i c'; rfl
        rw [hadd, Matrix.mul_add, Matrix.add_apply]
      map_smul' := fun a R => by
        ext ⟨j, c⟩
        change (H_raw_T1ᵀ * Matrix.of (a • R)) j c = a * (H_raw_T1ᵀ * Matrix.of R) j c
        have hsm : Matrix.of (a • R) = a • Matrix.of R := by ext i c'; rfl
        rw [hsm, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] }
  have hadj_a21 : ∀ w : E, IsJetAdjoint (fun _ => J_lin) (fun _ => Jstar_lin) w := fun _ v R => by
    unfold baseInner
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    rw [Fintype.sum_prod_type]
    have hlhs : ∑ i : Fin N, ∑ c : Fin C, (J_lin v i c) * R i c =
        ∑ i : Fin N, ∑ c : Fin C, ∑ j : Fin m_L, H_raw_T1 i j * v.ofLp (j, c) * R i c := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
      change (∑ j : Fin m_L, H_raw_T1 i j * v.ofLp (j, c)) * R i c = _
      rw [Finset.sum_mul]
    have hrhs : ∑ j : Fin m_L, ∑ c : Fin C, (Jstar_lin R).ofLp (j, c) * v.ofLp (j, c) =
        ∑ j : Fin m_L, ∑ c : Fin C, ∑ i : Fin N, (H_raw_T1 i j * R i c) * v.ofLp (j, c) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
      change (∑ i : Fin N, H_raw_T1 i j * R i c) * v.ofLp (j, c) = _
      rw [Finset.sum_mul]
    rw [hlhs, hrhs]
    calc ∑ i : Fin N, ∑ c : Fin C, ∑ j : Fin m_L, H_raw_T1 i j * v.ofLp (j, c) * R i c
        = ∑ i : Fin N, ∑ j : Fin m_L, ∑ c : Fin C, H_raw_T1 i j * v.ofLp (j, c) * R i c :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin m_L, ∑ i : Fin N, ∑ c : Fin C, H_raw_T1 i j * v.ofLp (j, c) * R i c := Finset.sum_comm
      _ = ∑ j : Fin m_L, ∑ c : Fin C, ∑ i : Fin N, (H_raw_T1 i j * R i c) * v.ofLp (j, c) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
            (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have hnorm_E : ∀ u : E, ‖u‖ ^ 2 = frobSq (ofE u) := fun u => by
    rw [EuclideanSpace.norm_sq_eq]
    unfold frobSq ofE
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by
      simp only [Matrix.of_apply, Real.norm_eq_abs, sq_abs]
  have hμ_a21_pos : 0 < μ_a21 := by
    have h1 : 0 < (1 - θ_leak) ^ 2 := sq_pos_of_pos (sub_pos.mpr hθ1)
    dsimp [μ_a21]
    positivity
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hT_ro
    have hT_ro' : B_ce.loss (Φ_ro (toVec W_T1)) - ε_goal ≤ (T_ro : ℝ) * ((η_out / 8) * c_act_ro) := by
      rwa [hloss_vec]
    obtain ⟨s, hs, hls⟩ := hCh13.2.2.1 hT_ro'
    exact ⟨s, hs, by rwa [hloss_vec] at hls⟩
  · intro V s hs hloss_s hHV0
    have hJ0 : J_ro (toVec (W_ro s)) (toVec V) = 0 := by
      have hof : ofVec (toVec V) = V := by ext j c; rfl
      ext ⟨i, c⟩
      change (H_emp * ofVec (toVec V)) i c = 0
      rw [hof]
      dsimp [H_emp]
      rw [Matrix.smul_mul, hHV0, smul_zero]
      rfl
    have hinv := hCh13.2.2.2.2 (toVec V) s hs (by rwa [hloss_vec]) hJ0
    have hfi : ∀ M : Matrix (Fin m_L) (Fin C) ℝ, dotProduct (toVec V) (toVec M) = frobInner V M := fun M => by
      unfold dotProduct frobInner toVec
      rw [Fintype.sum_prod_type]
    rwa [hfi, hfi] at hinv
  · intro hT_a21
    have hres := simplicity_bias_finite_horizon_dichotomy hN hC (fun u => J_lin u)
      (fun _ => J_lin) (fun _ => Jstar_lin) y_tr (fun s => toE (W_ro s)) T_a21
      (η := η_out) (μ₁ := μ_a21) (Λ₁ := (N : ℝ) * Λ_0 ^ 2) (K₂ := 0) (ε_goal := ε_goal)
      hη_pos hμ_a21_pos (by positivity) le_rfl hε
      (by
        have hmul := mul_le_mul_of_nonneg_left hη_a21 hN_pos.le
        linarith only [hmul])
      (by simp)
      (fun s _ hloss_s => by
        have hloss_s' : ε_goal < empiricalCELoss (fun i c => (H_raw_T1 * W_ro s) i c) y_tr := hloss_s
        refine ⟨?_, hadj_a21 _, ?_, ?_, ?_⟩
        · ext ⟨j, c⟩
          let R_s : LogitSpace N C :=
            baseResidual (logitProb (fun i' c' => (H_raw_T1 * W_ro s) i' c')) y_tr
          change (W_ro s - η_out • (H_raw_T1ᵀ * Matrix.of R_s)) j c =
            (W_ro s) j c + η_out * -(H_raw_T1ᵀ * Matrix.of R_s) j c
          rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        · intro u
          have h1 := hOp (ofE u)
          have hscale : baseNormSq (J_lin u) = (N : ℝ) * frobSq (H_emp * ofE u) := by
            unfold baseNormSq frobSq J_lin H_emp
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
              mul_pow, _root_.one_div_pow, Real.sq_sqrt hN_pos.le]
            field_simp [hN_pos.ne']
            rfl
          rw [hscale, hnorm_E]
          have h2 := mul_le_mul_of_nonneg_left h1 hN_pos.le
          linarith only [h2]
        · have hdef0 : discreteTwoJetDefect (fun u => J_lin u) (fun _ => J_lin) (toE (W_ro s)) η_out
              (-(Jstar_lin (baseResidual (logitProb (J_lin (toE (W_ro s)))) y_tr))) = 0 := by
            unfold discreteTwoJetDefect
            dsimp only
            rw [map_add, map_smul]
            abel
          rw [hdef0]
          have hz : baseNorm (0 : LogitSpace N C) = 0 := by
            unfold baseNorm baseNormSq
            simp
          rw [hz]
          norm_num
        · rw [jetMetric1_quad_eq_norm_sq (hadj_a21 _)]
          rw [hnorm_E]
          let R_s : LogitSpace N C := baseResidual (logitProb (fun i' c' => (H_raw_T1 * W_ro s) i' c')) y_tr
          let R_emp : Matrix (Fin N) (Fin C) ℝ := Matrix.of fun i c => Real.sqrt (N : ℝ) * R_s i c
          have hPyth := Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity.active_laplacian_pythagorean_energy_floor
            U R_emp hU
          have hsub_s := (hSub_ro (W_ro s) hloss_s').2
          have hTail_le : frobSq (R_emp - U * (Uᵀ * R_emp)) ≤ frobSq R_emp := by
            have hnn : 0 ≤ frobSq (Uᵀ * R_emp) :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            linarith only [hPyth.1, hnn]
          have hLC : δ_0 ^ 2 * frobSq (R_emp - U * (Uᵀ * R_emp)) ≤
              θ_leak ^ 2 * (μ_act * (frobSq R_emp - frobSq (R_emp - U * (Uᵀ * R_emp)))) := by
            have h1 : δ_0 ^ 2 * frobSq (R_emp - U * (Uᵀ * R_emp)) ≤ δ_0 ^ 2 * frobSq R_emp :=
              mul_le_mul_of_nonneg_left hTail_le (sq_nonneg _)
            have h2 : δ_0 ^ 2 * frobSq R_emp ≤ (θ_leak ^ 2 * (μ_act * c_sub)) * frobSq R_emp :=
              mul_le_mul_of_nonneg_right hLeakCap_a21
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            have h3 : (θ_leak ^ 2 * (μ_act * c_sub)) * frobSq R_emp ≤
                θ_leak ^ 2 * (μ_act * (frobSq R_emp - frobSq (R_emp - U * (Uᵀ * R_emp)))) := by
              have h4 : c_sub * frobSq R_emp ≤ frobSq R_emp - frobSq (R_emp - U * (Uᵀ * R_emp)) := by
                linarith only [hPyth.1, hsub_s]
              have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg θ_leak) hμ.le)
              linarith only [h5]
            exact h1.trans (h2.trans h3)
          have hfl := (Paper.Library.RatchetFlow.HyperbolicCoupled.ActiveLaplacianSchurCoercivity.active_shell_coercivity_gradient_floor
            U H_emp R_emp hU hμ.le hCoerc le_rfl le_rfl).2.2.2 hθ0 hθ1.le hLeak hLC
          have hHT : H_empᵀ * R_emp = H_raw_T1ᵀ * Matrix.of R_s := by
            ext j c
            simp only [H_emp, R_emp, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
              Matrix.of_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            field_simp [hsqN]
          have hR_norm : frobSq R_emp = (N : ℝ) * baseNormSq R_s := by
            unfold frobSq baseNormSq R_emp
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [Matrix.of_apply, mul_pow, Real.sq_sqrt hN_pos.le]
          have hmono : μ_a21 * baseNormSq R_s ≤
              (1 - θ_leak) ^ 2 * μ_act * (frobSq R_emp - frobSq (R_emp - U * (Uᵀ * R_emp))) := by
            have h4 : c_sub * frobSq R_emp ≤ frobSq R_emp - frobSq (R_emp - U * (Uᵀ * R_emp)) := by
              linarith only [hPyth.1, hsub_s]
            rw [hR_norm] at h4
            have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg (1 - θ_leak)) hμ.le)
            have h5' : μ_a21 * baseNormSq R_s =
                (1 - θ_leak) ^ 2 * μ_act * (c_sub * ((N : ℝ) * baseNormSq R_s)) := by
              dsimp [μ_a21]
              ring
            rw [h5', hR_norm]
            exact h5
          have hofE : ofE (Jstar_lin R_s) = H_raw_T1ᵀ * Matrix.of R_s := by
            ext j c
            rfl
          change μ_a21 * baseNormSq R_s ≤ frobSq (ofE (Jstar_lin R_s))
          rw [hofE, ← hHT]
          exact hmono.trans hfl) hT_a21
    exact hres


end
end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
