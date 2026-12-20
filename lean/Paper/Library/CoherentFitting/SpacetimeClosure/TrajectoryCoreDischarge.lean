module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
public import Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.TrajectoryCoreDischarge`
Pure-`(M2)` (`v4.35.0`, `0 sorry`, `0` concrete activations, `0` limits/Grönwall) horizon-free CE
residual-budget Frobenius drift & all-layer active-core survival for `simMultiCESGDTraj` at
arbitrary depth `L = k + 2 ≥ 2` (`∀ k : ℕ`): `simMultiCESGDStep_frob_step_bounds`,
`simMultiCESGDTraj_frob_budget_of_ce_sum`, `opNorm_add_frob_le`, `simMultiDeltaTrace_norm_le_of_op`,
and `simMultiZTrace_all_layer_active_core_of_op_frob`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.SpacetimeClosure.TrajectoryCoreDischarge

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.Common.LinearAlgebra (frobSq vecNormSq vecNorm)
open Paper.Library.CoherentFitting.SpacetimeClosure.HorizonFreeDeepClosure
  (vecNormSq_nonneg vecNorm_nonneg sq_vecNorm vecNorm_smul vecNorm_add_le vecNorm_sub_le)
open Paper.Library.CoherentFitting.RandomEnsemble.PullbackConcentration
  (meanZeroProj vecNormSq_meanZeroProj_le vecNorm_meanZeroProj_le)
open Paper.Library.CoherentFitting.RandomEnsemble.ActiveCenterEnsemble (m2ActiveCenter)
open Paper.Library.CoherentFitting.SpacetimeClosure.LargeStepCatapultShear (mat_mulVec_norm_le_frob)
open Paper.Library.CoherentFitting.SpacetimeClosure.MultilayerModel
open Paper.Library.CoherentFitting.SpacetimeClosure.TemporalRatchetChain (temporal_active_bulk_secant_of_rms)

noncomputable section
set_option autoImplicit false

/-! ## Section 1 — Horizon-Free CE Residual-Budget Drift & All-Layer Active-Core Survival -/

private lemma frob_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobSq (c • A)) = |c| * Real.sqrt (frobSq A) := by
  have hsq : frobSq (c • A) = c ^ 2 * frobSq A := by
    unfold frobSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [Matrix.smul_apply, mul_pow]
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma frob_outer {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    Real.sqrt (frobSq (Matrix.of fun i j => u i * v j)) = vecNorm u * vecNorm v := by
  have hsq : frobSq (Matrix.of fun i j => u i * v j) = vecNormSq u * vecNormSq v := by
    unfold frobSq vecNormSq; simp only [Matrix.of_apply, mul_pow]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [hsq, Real.sqrt_mul (vecNormSq_nonneg u)]; rfl

private lemma frob_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobSq (A + B)) ≤ Real.sqrt (frobSq A) + Real.sqrt (frobSq B) := by
  let a : Fin m → ℝ := fun i => vecNorm (A i); let b : Fin m → ℝ := fun i => vecNorm (B i)
  have hfa : vecNormSq a = frobSq A := by
    unfold vecNormSq frobSq a; exact Finset.sum_congr rfl fun i _ => sq_vecNorm (A i)
  have hfb : vecNormSq b = frobSq B := by
    unfold vecNormSq frobSq b; exact Finset.sum_congr rfl fun i _ => sq_vecNorm (B i)
  have hfab : frobSq (A + B) ≤ vecNormSq (a + b) := by
    unfold frobSq vecNormSq; refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ j : Fin n, ((A + B) i j) ^ 2 = vecNorm (A i + B i) ^ 2 := (sq_vecNorm (A i + B i)).symm
      _ ≤ (a i + b i) ^ 2 := pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_add_le (A i) (B i)) 2
  simpa [vecNorm, hfa, hfb] using (Real.sqrt_le_sqrt hfab).trans (vecNorm_add_le a b)

private lemma frob_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    Real.sqrt (frobSq (A - B)) ≤ Real.sqrt (frobSq A) + Real.sqrt (frobSq B) := by
  have hneg : frobSq (-B) = frobSq B := by unfold frobSq; simp
  simpa [sub_eq_add_neg, hneg] using frob_add_le A (-B)

/-- **1-Step Frobenius & Output-Norm Drift Bounds** for `simMultiCESGDStep` at depth `L = k + 2`. -/
theorem simMultiCESGDStep_frob_step_bounds
    (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (μ : Fin d → ℝ) (η₁ : ℝ) (η_hid : Fin (k + 1) → ℝ) (η_out η_b : ℝ) (θ : SimMultiParam k m d)
    (hη₁ : 0 ≤ η₁) (hη_hid : ∀ ℓ : Fin (k + 1), 0 ≤ η_hid ℓ) (hη_out : 0 ≤ η_out) :
    let θ' := simMultiCESGDStep W z_2 μ η₁ η_hid η_out η_b θ
    let q_plus := simMultiQPos W z_2 μ θ; let q_minus := simMultiQNeg W z_2 μ θ
    let h_plus := simMultiHTrace W.σ z_2 θ μ; let h_minus := simMultiHTrace W.σ z_2 θ (-μ)
    let δ_plus := simMultiDeltaTrace W z_2 θ μ; let δ_minus := simMultiDeltaTrace W z_2 θ (-μ)
    vecNorm (θ'.w_out - θ.w_out) ≤ (η_out / 2) *
      (q_plus * vecNorm (h_plus (Fin.last (k + 1))) + q_minus * vecNorm (h_minus (Fin.last (k + 1)))) ∧
    (∀ ℓ : Fin (k + 1), Real.sqrt (frobSq (θ'.W_hid ℓ - θ.W_hid ℓ)) ≤ (η_hid ℓ / 2) *
      (q_plus * vecNorm (δ_plus ℓ.succ) * vecNorm (h_plus ℓ.castSucc) +
        q_minus * vecNorm (δ_minus ℓ.succ) * vecNorm (h_minus ℓ.castSucc))) ∧
    Real.sqrt (frobSq (θ'.W₁ - θ.W₁)) ≤
      (η₁ / 2) * vecNorm μ * (q_plus * vecNorm (δ_plus 0) + q_minus * vecNorm (δ_minus 0)) := by
  intro θ' q_plus q_minus h_plus h_minus δ_plus δ_minus
  obtain ⟨⟨hq_pos, _⟩, ⟨hq_neg, _⟩⟩ := simMultiQ_bounds W z_2 μ θ
  refine ⟨?_, fun ℓ => ?_, ?_⟩
  · have hvec : θ'.w_out - θ.w_out =
        (η_out / 2) • (q_plus • h_plus (Fin.last (k + 1)) - q_minus • h_minus (Fin.last (k + 1))) := by
      ext j; simp only [θ', simMultiCESGDStep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hvec, vecNorm_smul, abs_of_nonneg (by linarith)]
    refine mul_le_mul_of_nonneg_left ((vecNorm_sub_le _ _).trans ?_) (by linarith)
    rw [vecNorm_smul, vecNorm_smul, abs_of_nonneg hq_pos.le, abs_of_nonneg hq_neg.le]
  · let Op : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => δ_plus ℓ.succ i * h_plus ℓ.castSucc j
    let Om : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => δ_minus ℓ.succ i * h_minus ℓ.castSucc j
    have hmat : θ'.W_hid ℓ - θ.W_hid ℓ = (η_hid ℓ / 2) • (q_plus • Op - q_minus • Om) := by
      ext i j; simp only [θ', simMultiCESGDStep, Op, Om, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]; ring
    rw [hmat, frob_smul, abs_of_nonneg (by linarith [hη_hid ℓ])]
    refine mul_le_mul_of_nonneg_left ((frob_sub_le _ _).trans ?_) (by linarith [hη_hid ℓ])
    rw [frob_smul, frob_smul, abs_of_nonneg hq_pos.le, abs_of_nonneg hq_neg.le, frob_outer, frob_outer]
    exact le_of_eq (by ring)
  · let u : Fin m → ℝ := q_plus • δ_plus 0 + q_minus • δ_minus 0
    have hmat : θ'.W₁ - θ.W₁ = (η₁ / 2) • Matrix.of fun j c => u j * μ c := by
      ext j c; simp only [θ', simMultiCESGDStep, u, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hmat, frob_smul, abs_of_nonneg (by linarith), frob_outer]
    have hu_le : vecNorm u ≤ q_plus * vecNorm (δ_plus 0) + q_minus * vecNorm (δ_minus 0) := by
      refine (vecNorm_add_le _ _).trans ?_
      rw [vecNorm_smul, vecNorm_smul, abs_of_nonneg hq_pos.le, abs_of_nonneg hq_neg.le]
    calc (η₁ / 2) * (vecNorm u * vecNorm μ) = (η₁ / 2) * vecNorm μ * vecNorm u := by ring
      _ ≤ (η₁ / 2) * vecNorm μ * (q_plus * vecNorm (δ_plus 0) + q_minus * vecNorm (δ_minus 0)) :=
          mul_le_mul_of_nonneg_left hu_le (mul_nonneg (by linarith) (vecNorm_nonneg μ))

/-- **Horizon-Free CE Residual-Budget Frobenius Drift** (`0` Grönwall `exp (C η T)`):
cumulative parameter drift at step `t` is bounded linearly by `∑_{s < t} (q_+(s) + q_-(s))`. -/
theorem simMultiCESGDTraj_frob_budget_of_ce_sum
    (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (μ : Fin d → ℝ) (η₁ : ℝ) (η_hid : Fin (k + 1) → ℝ) (η_out η_b : ℝ)
    (θ_0 : SimMultiParam k m d) (t : ℕ) {B_h B_δ : ℝ}
    (hη₁ : 0 ≤ η₁) (hη_hid : ∀ ℓ : Fin (k + 1), 0 ≤ η_hid ℓ) (hη_out : 0 ≤ η_out)
    (h_h : ∀ s < t, ∀ ℓ : Fin (k + 2),
      vecNorm (simMultiHTrace W.σ z_2 (simMultiCESGDTraj W z_2 μ η₁ η_hid η_out η_b θ_0 s) μ ℓ) ≤ B_h ∧
      vecNorm (simMultiHTrace W.σ z_2 (simMultiCESGDTraj W z_2 μ η₁ η_hid η_out η_b θ_0 s) (-μ) ℓ) ≤ B_h)
    (h_δ : ∀ s < t, ∀ ℓ : Fin (k + 2),
      vecNorm (simMultiDeltaTrace W z_2 (simMultiCESGDTraj W z_2 μ η₁ η_hid η_out η_b θ_0 s) μ ℓ) ≤ B_δ ∧
      vecNorm (simMultiDeltaTrace W z_2 (simMultiCESGDTraj W z_2 μ η₁ η_hid η_out η_b θ_0 s) (-μ) ℓ) ≤ B_δ) :
    let traj := simMultiCESGDTraj W z_2 μ η₁ η_hid η_out η_b θ_0
    let ce_sum := ∑ s ∈ Finset.range t, (simMultiQPos W z_2 μ (traj s) + simMultiQNeg W z_2 μ (traj s))
    vecNorm ((traj t).w_out - θ_0.w_out) ≤ (η_out / 2) * B_h * ce_sum ∧
    (∀ ℓ : Fin (k + 1),
      Real.sqrt (frobSq ((traj t).W_hid ℓ - θ_0.W_hid ℓ)) ≤ (η_hid ℓ / 2) * B_h * B_δ * ce_sum) ∧
    Real.sqrt (frobSq ((traj t).W₁ - θ_0.W₁)) ≤ (η₁ / 2) * vecNorm μ * B_δ * ce_sum := by
  induction t with
  | zero => simp [simMultiCESGDTraj, frobSq, vecNorm, vecNormSq]
  | succ t ih =>
      let traj := simMultiCESGDTraj W z_2 μ η₁ η_hid η_out η_b θ_0
      have ih_t := ih (fun s hs => h_h s (Nat.lt_succ_of_lt hs)) (fun s hs => h_δ s (Nat.lt_succ_of_lt hs))
      have h_step := simMultiCESGDStep_frob_step_bounds W z_2 μ η₁ η_hid η_out η_b (traj t) hη₁ hη_hid hη_out
      have hh_t := h_h t (Nat.lt_succ_self t); have hδ_t := h_δ t (Nat.lt_succ_self t)
      have hBδ_nn : 0 ≤ B_δ := (vecNorm_nonneg _).trans (hδ_t 0).1
      obtain ⟨⟨hq_pos, _⟩, ⟨hq_neg, _⟩⟩ := simMultiQ_bounds W z_2 μ (traj t)
      set qp := simMultiQPos W z_2 μ (traj t); set qm := simMultiQNeg W z_2 μ (traj t)
      set ce_t := ∑ s ∈ Finset.range t, (simMultiQPos W z_2 μ (traj s) + simMultiQNeg W z_2 μ (traj s))
      have hsum : (∑ s ∈ Finset.range (t + 1),
          (simMultiQPos W z_2 μ (traj s) + simMultiQNeg W z_2 μ (traj s))) = ce_t + (qp + qm) :=
        Finset.sum_range_succ _ t
      refine ⟨?_, fun ℓ => ?_, ?_⟩
      · have hh_top := hh_t (Fin.last (k + 1))
        have hle : qp * vecNorm (simMultiHTrace W.σ z_2 (traj t) μ (Fin.last (k + 1))) +
            qm * vecNorm (simMultiHTrace W.σ z_2 (traj t) (-μ) (Fin.last (k + 1))) ≤ B_h * (qp + qm) := by
          nlinarith [hh_top.1, hh_top.2, hq_pos.le, hq_neg.le]
        have h_out_s : vecNorm ((traj (t + 1)).w_out - (traj t).w_out) ≤ (η_out / 2) * B_h * (qp + qm) :=
          h_step.1.trans ((mul_le_mul_of_nonneg_left hle (by linarith)).trans_eq (by ring))
        have htri := vecNorm_add_le ((traj (t + 1)).w_out - (traj t).w_out) ((traj t).w_out - θ_0.w_out)
        rw [sub_add_sub_cancel] at htri; rw [hsum]; linarith [htri, ih_t.1]
      · have hh_l := hh_t ℓ.castSucc; have hδ_l := hδ_t ℓ.succ
        have hp_bd := mul_le_mul hδ_l.1 hh_l.1 (vecNorm_nonneg _) hBδ_nn
        have hm_bd := mul_le_mul hδ_l.2 hh_l.2 (vecNorm_nonneg _) hBδ_nn
        have hle : qp * vecNorm (simMultiDeltaTrace W z_2 (traj t) μ ℓ.succ) *
              vecNorm (simMultiHTrace W.σ z_2 (traj t) μ ℓ.castSucc) +
            qm * vecNorm (simMultiDeltaTrace W z_2 (traj t) (-μ) ℓ.succ) *
              vecNorm (simMultiHTrace W.σ z_2 (traj t) (-μ) ℓ.castSucc) ≤ B_h * B_δ * (qp + qm) := by
          nlinarith [hq_pos.le, hq_neg.le, hp_bd, hm_bd]
        have h_hid_s : Real.sqrt (frobSq ((traj (t + 1)).W_hid ℓ - (traj t).W_hid ℓ)) ≤
            (η_hid ℓ / 2) * B_h * B_δ * (qp + qm) :=
          (h_step.2.1 ℓ).trans ((mul_le_mul_of_nonneg_left hle (by linarith [hη_hid ℓ])).trans_eq (by ring))
        have htri := frob_add_le ((traj (t + 1)).W_hid ℓ - (traj t).W_hid ℓ) ((traj t).W_hid ℓ - θ_0.W_hid ℓ)
        rw [sub_add_sub_cancel] at htri; rw [hsum]; linarith [htri, ih_t.2.1 ℓ]
      · have hδ_0 := hδ_t 0
        have hle : qp * vecNorm (simMultiDeltaTrace W z_2 (traj t) μ 0) +
            qm * vecNorm (simMultiDeltaTrace W z_2 (traj t) (-μ) 0) ≤ B_δ * (qp + qm) := by
          nlinarith [hδ_0.1, hδ_0.2, hq_pos.le, hq_neg.le]
        have h_w1_s : Real.sqrt (frobSq ((traj (t + 1)).W₁ - (traj t).W₁)) ≤
            (η₁ / 2) * vecNorm μ * B_δ * (qp + qm) :=
          h_step.2.2.trans ((mul_le_mul_of_nonneg_left hle
            (mul_nonneg (by linarith) (vecNorm_nonneg μ))).trans_eq (by ring))
        have htri := frob_add_le ((traj (t + 1)).W₁ - (traj t).W₁) ((traj t).W₁ - θ_0.W₁)
        rw [sub_add_sub_cancel] at htri; rw [hsum]; linarith [htri, ih_t.2.2]

/-- Perturbed operator-norm bound `‖A‖_op ≤ G_0 + B_frob` from `‖A_0‖_op ≤ G_0` and `‖A - A_0‖_F ≤ B_frob`. -/
lemma opNorm_add_frob_le {m n : ℕ} (A A_0 : Matrix (Fin m) (Fin n) ℝ) {G_0 B_frob : ℝ}
    (hop : ∀ v : Fin n → ℝ, vecNorm (A_0 *ᵥ v) ≤ G_0 * vecNorm v)
    (hfrob : Real.sqrt (frobSq (A - A_0)) ≤ B_frob) (v : Fin n → ℝ) :
    vecNorm (A *ᵥ v) ≤ (G_0 + B_frob) * vecNorm v := by
  have hrew : A *ᵥ v = A_0 *ᵥ v + (A - A_0) *ᵥ v := by rw [Matrix.sub_mulVec]; simp [add_sub_cancel]
  have hf := (mat_mulVec_norm_le_frob (A - A_0) v).trans (mul_le_mul_of_nonneg_right hfrob (vecNorm_nonneg v))
  rw [hrew]; linarith [vecNorm_add_le (A_0 *ᵥ v) ((A - A_0) *ᵥ v), hop v]

/-- Layerwise backward-delta norm envelope under transpose operator-norm control `G_op`. -/
lemma simMultiDeltaTrace_norm_le_of_op (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (θ : SimMultiParam k m d) (x : Fin d → ℝ) {G_op : ℝ} (hGop : 0 ≤ G_op)
    (hopT : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm ((θ.W_hid ℓ)ᵀ *ᵥ v) ≤ G_op * vecNorm v)
    (ℓ : Fin (k + 2)) :
    vecNorm (simMultiDeltaTrace W z_2 θ x ℓ) ≤
      (W.L_σ * G_op) ^ (k + 1 - ℓ.val) * (W.L_σ * vecNorm (meanZeroProj θ.w_out)) := by
  suffices h : ∀ r : Fin (k + 2), vecNorm (simMultiDeltaTrace W z_2 θ x r.rev) ≤
      (W.L_σ * G_op) ^ r.val * (W.L_σ * vecNorm (meanZeroProj θ.w_out)) by
    simpa [Fin.val_rev, show k + 1 - (k + 1 - ℓ.val) = ℓ.val by omega] using h ℓ.rev
  refine Fin.induction ?_ fun r ih => ?_
  · rw [Fin.rev_zero, Fin.val_zero, pow_zero, one_mul]; exact simMultiDeltaTrace_last_norm_le W z_2 θ x
  · rw [Fin.rev_succ, Fin.val_succ, pow_succ]; rw [Fin.rev_castSucc, Fin.val_castSucc] at ih
    have hhop := mul_le_mul_of_nonneg_left
      (hopT r.rev (simMultiDeltaTrace W z_2 θ x r.rev.succ)) W.hL_pos.le
    exact (simMultiDeltaTrace_castSucc_norm_le W z_2 θ x r.rev).trans (hhop.trans
      ((le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left ih (mul_nonneg W.hL_pos.le hGop)).trans_eq (by ring))))

private lemma simMultiZTrace_rms_single_of_op (W : OrderKJetMotherWavelet) (z_2 : ℝ) {k m d : ℕ}
    (θ : SimMultiParam k m d) (x : Fin d → ℝ) {B_0 G_op : ℝ} (hB0 : 0 ≤ B_0) (hGop : 0 ≤ G_op)
    (hW1 : vecNormSq (θ.W₁ *ᵥ x) ≤ (m : ℝ) * B_0 ^ 2)
    (hop : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm (θ.W_hid ℓ *ᵥ v) ≤ G_op * vecNorm v) :
    ∀ ℓ : Fin (k + 2), vecNormSq (fun i => simMultiZTrace W.σ z_2 θ x ℓ i - z_2) ≤
      (m : ℝ) * ((W.L_σ * G_op) ^ ℓ.val * B_0) ^ 2 := by
  refine Fin.induction ?_ fun ℓ ih => ?_
  · rw [Fin.val_zero, pow_zero, one_mul]
    have heq : (fun i => simMultiZTrace W.σ z_2 θ x 0 i - z_2) = meanZeroProj (θ.W₁ *ᵥ x) := by
      ext i; rw [simMultiZTrace_zero]; simp
    rw [heq]; exact (vecNormSq_meanZeroProj_le _).trans hW1
  · rw [Fin.val_castSucc] at ih
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hLG_nn : 0 ≤ W.L_σ * G_op := mul_nonneg W.hL_pos.le hGop
    have hfac_nn : 0 ≤ (W.L_σ * G_op) ^ ℓ.val * B_0 := mul_nonneg (pow_nonneg hLG_nn _) hB0
    have hih_vn : vecNorm (fun i => simMultiZTrace W.σ z_2 θ x ℓ.castSucc i - z_2) ≤
        Real.sqrt (m : ℝ) * ((W.L_σ * G_op) ^ ℓ.val * B_0) := by
      have hrt := Real.sqrt_le_sqrt ih; rwa [Real.sqrt_mul hm_nn, Real.sqrt_sq hfac_nn] at hrt
    have heq : (fun i => simMultiZTrace W.σ z_2 θ x ℓ.succ i - z_2) =
        meanZeroProj (θ.W_hid ℓ *ᵥ simMultiHTrace W.σ z_2 θ x ℓ.castSucc) := by
      ext i; rw [simMultiZTrace_succ, add_sub_cancel_right]; rfl
    have hvn : vecNorm (fun i => simMultiZTrace W.σ z_2 θ x ℓ.succ i - z_2) ≤
        Real.sqrt (m : ℝ) * ((W.L_σ * G_op) ^ ℓ.succ.val * B_0) := by
      rw [heq]; refine (vecNorm_meanZeroProj_le _).trans ((hop ℓ _).trans ?_)
      refine (mul_le_mul_of_nonneg_left (simMultiHTrace_norm_le W z_2 θ x ℓ.castSucc) hGop).trans ?_
      rw [Fin.val_succ, pow_succ]
      exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hih_vn hLG_nn).trans_eq (by ring))
    rw [← sq_vecNorm]; exact (pow_le_pow_left₀ (vecNorm_nonneg _) hvn 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hm_nn])

/-- **All-Layer Inductive Pre-Activation RMS Envelope & Active-Core Secant Survival**
across arbitrary depth `L = k + 2 ≥ 2` (`∀ ℓ : Fin (k + 2)`). -/
theorem simMultiZTrace_all_layer_active_core_of_op_frob
    (W : OrderKJetMotherWavelet) {z_star : ℝ} (hz_star : z_star ∈ W.S_active)
    {k m d : ℕ} (θ : SimMultiParam k m d) (μ : Fin d → ℝ) {B_0 G_op ρ_out : ℝ}
    (hB0 : 0 ≤ B_0) (hGop : 0 ≤ G_op) (hW1 : vecNormSq (θ.W₁ *ᵥ μ) ≤ (m : ℝ) * B_0 ^ 2)
    (hop : ∀ ℓ : Fin (k + 1), ∀ v : Fin m → ℝ, vecNorm (θ.W_hid ℓ *ᵥ v) ≤ G_op * vecNorm v) :
    let z_2 := m2ActiveCenter W hz_star
    let w_min := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.h)
    let r_act := W.κ_wave / ((2 : ℝ) ^ W.k_star * W.L_σ)
    (∀ ℓ : Fin (k + 2),
      vecNormSq (simMultiZTrace W.σ z_2 θ μ ℓ - fun _ => z_2) ≤ (m : ℝ) * ((W.L_σ * G_op) ^ ℓ.val * B_0) ^ 2 ∧
      vecNormSq (simMultiZTrace W.σ z_2 θ (-μ) ℓ - fun _ => z_2) ≤ (m : ℝ) * ((W.L_σ * G_op) ^ ℓ.val * B_0) ^ 2) ∧
    (W.L_σ * G_op ≤ 1 → 2 * (B_0 / r_act) ^ 2 ≤ ρ_out →
      ∀ ℓ : Fin (k + 2), (1 - ρ_out) * (m : ℝ) ≤ ((Finset.univ.filter fun i : Fin m =>
        w_min ≤ symSecant W.σ W.h (simMultiZTrace W.σ z_2 θ μ ℓ i) ∧
        w_min ≤ symSecant W.σ W.h (simMultiZTrace W.σ z_2 θ (-μ) ℓ i)).card : ℝ)) := by
  intro z_2 w_min r_act
  have hW1_neg : vecNormSq (θ.W₁ *ᵥ (-μ)) ≤ (m : ℝ) * B_0 ^ 2 := by
    have heq : vecNormSq (θ.W₁ *ᵥ (-μ)) = vecNormSq (θ.W₁ *ᵥ μ) := by
      rw [Matrix.mulVec_neg]; unfold vecNormSq; simp
    rwa [heq]
  have hp := simMultiZTrace_rms_single_of_op W z_2 θ μ hB0 hGop hW1 hop
  have hm := simMultiZTrace_rms_single_of_op W z_2 θ (-μ) hB0 hGop hW1_neg hop
  refine ⟨fun ℓ => ⟨hp ℓ, hm ℓ⟩, fun hLG hρ ℓ => ?_⟩
  have hLG_nn : 0 ≤ W.L_σ * G_op := mul_nonneg W.hL_pos.le hGop
  have hsq : ((W.L_σ * G_op) ^ ℓ.val * B_0) ^ 2 ≤ B_0 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg hLG_nn _) hB0)
      (mul_le_of_le_one_left hB0 (pow_le_one₀ hLG_nn hLG)) 2
  exact temporal_active_bulk_secant_of_rms W hz_star _ _ hB0
    ((hp ℓ).trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg m)))
    ((hm ℓ).trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg m))) hρ

end
end Paper.Library.CoherentFitting.SpacetimeClosure.TrajectoryCoreDischarge
