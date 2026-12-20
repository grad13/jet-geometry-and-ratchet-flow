module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Definition.ModelAxioms.M1_RedundantJetFiber
public import Paper.Library.JetGeometry.SingularFiltration
import Mathlib.Tactic

/-!
# Paper.Chapters.Ch03_SingularFiltration.IntrinsicFiltration — Intrinsic Singular Filtration & Transversality

Proves the intrinsic singular filtration theorems of Chapter 3:
- `intrinsic_filtration_gauge_invariance`: diffeomorphism and left–right (`𝒜`-equivalence)
  gauge invariance of `K₁`, `K₂`, `K₂_str`, `II_sing`, `im(II_u)`, and `III_sing`;
- `continuous_gauge_symmetry_mem_K2_str`: every continuous function-preserving symmetry
  tangent lies unconditionally in `K₂_str`;
- `transversality_forces_K2_str_eq_bot`: 1-jet transversality forces `K₂_str = ⊥`.
-/

namespace Paper.Chapters.Ch03_SingularFiltration.IntrinsicFiltration

open Paper.Library.JetGeometry.SingularFiltration

@[expose] public section
noncomputable section
set_option autoImplicit false

/-- **Theorem 2.1 (Intrinsic Singular Jet Filtration & Diffeomorphism Gauge Invariance)**:
Let `(DPhi0, D2Phi0, D3Phi0)` be the 3-jet of `Φ : E → F` at `θ₀`, and
let `(J_psi : E ≃ₗ[ℝ] E, Q_psi, C_psi)` be any invertible parameter-space coordinate change 3-jet.
Define the pulled-back 3-jet `(DPhi', D2Phi', D3Phi')` of `Φ ∘ ψ`. Then:
1. **Filtration inclusion**: `K₂_str ≤ K₂ ≤ K₁`.
2. **Range & `K₁` invariance**: `im DPhi' = im DPhi0` and `u ∈ ker DPhi' ↔ J_psi u ∈ ker DPhi0`.
3. **Gauge invariance of `II_sing` (`Q_psi`-independence)**: for all `u, v : E`,
   `mkQ (im DPhi0) (D2Phi' u v) = mkQ (im DPhi0) (D2Phi0 (J_psi u) (J_psi v))`.
4. **Invariance of `K₂`, `K₂_str`, and directional cokernel birth image `im(II_u)`**.
5. **Gauge invariance of `III_sing` on `K₂_str` (`Q_psi`- and `C_psi`-independence)**.
6. **Full left–right (`𝒜`-equivalence) invariance** of `II_sing` on `E × K₁` and `III_sing` on `K₂_str`. -/
theorem intrinsic_filtration_gauge_invariance
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (D3Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] F)
    (J_psi : E ≃ₗ[ℝ] E) (Q_psi : E →ₗ[ℝ] E →ₗ[ℝ] E) (C_psi : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) :
    let I1 := LinearMap.range DPhi0
    let q := Submodule.mkQ I1
    let DPhi' : E →ₗ[ℝ] F := DPhi0.comp J_psi.toLinearMap
    let D2Phi' : E →ₗ[ℝ] E →ₗ[ℝ] F :=
      LinearMap.mk₂ ℝ (fun u v => D2Phi0 (J_psi u) (J_psi v) + DPhi0 (Q_psi u v))
        (fun u₁ u₂ v => by simp [map_add]; abel)
        (fun c u v => by simp [map_smul, smul_add])
        (fun u v₁ v₂ => by simp [map_add]; abel)
        (fun c u v => by simp [map_smul, smul_add])
    let D3Phi' : E → E → E → F := fun u v w =>
      D3Phi0 (J_psi u) (J_psi v) (J_psi w) +
      D2Phi0 (Q_psi u v) (J_psi w) +
      D2Phi0 (Q_psi u w) (J_psi v) +
      D2Phi0 (Q_psi v w) (J_psi u) +
      DPhi0 (C_psi u v w)
    (strongPorteousKernel DPhi0 D2Phi0 ≤ porteousKernel DPhi0 D2Phi0 ∧
      porteousKernel DPhi0 D2Phi0 ≤ LinearMap.ker DPhi0) ∧
    (LinearMap.range DPhi' = I1 ∧
      ∀ u : E, u ∈ LinearMap.ker DPhi' ↔ J_psi u ∈ LinearMap.ker DPhi0) ∧
    (∀ u v : E, q (D2Phi' u v) = q (D2Phi0 (J_psi u) (J_psi v))) ∧
    ((∀ v : E, v ∈ porteousKernel DPhi' D2Phi' ↔ J_psi v ∈ porteousKernel DPhi0 D2Phi0) ∧
     (∀ v : E, v ∈ strongPorteousKernel DPhi' D2Phi' ↔
        J_psi v ∈ strongPorteousKernel DPhi0 D2Phi0) ∧
     (∀ u : E, {y : F ⧸ I1 | ∃ v ∈ LinearMap.ker DPhi', q (D2Phi' u v) = y} =
       {y : F ⧸ I1 | ∃ w ∈ LinearMap.ker DPhi0, q (D2Phi0 (J_psi u) w) = y})) ∧
    (∀ u v w : E,
      u ∈ strongPorteousKernel DPhi' D2Phi' →
      v ∈ strongPorteousKernel DPhi' D2Phi' →
      w ∈ strongPorteousKernel DPhi' D2Phi' →
      q (D3Phi' u v w) = q (D3Phi0 (J_psi u) (J_psi v) (J_psi w))) ∧
    (∀ (J_chi : F ≃ₗ[ℝ] F) (Q_chi : F →ₗ[ℝ] F →ₗ[ℝ] F) (u v : E),
      (u ∈ LinearMap.ker DPhi' ∨ v ∈ LinearMap.ker DPhi') →
      Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
        (J_chi (D2Phi' u v) + Q_chi (DPhi' u) (DPhi' v)) =
      Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
        (J_chi (D2Phi0 (J_psi u) (J_psi v)))) ∧
    (∀ (J_chi : F ≃ₗ[ℝ] F) (Q_chi : F →ₗ[ℝ] F →ₗ[ℝ] F) (C_chi : F →ₗ[ℝ] F →ₗ[ℝ] F →ₗ[ℝ] F)
      (u v w : E),
      u ∈ strongPorteousKernel DPhi' D2Phi' →
      v ∈ strongPorteousKernel DPhi' D2Phi' →
      w ∈ strongPorteousKernel DPhi' D2Phi' →
      Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
        (J_chi (D3Phi' u v w) + Q_chi (D2Phi' u v) (DPhi' w) +
         Q_chi (D2Phi' u w) (DPhi' v) + Q_chi (D2Phi' v w) (DPhi' u) +
         C_chi (DPhi' u) (DPhi' v) (DPhi' w)) =
      Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
        (J_chi (D3Phi0 (J_psi u) (J_psi v) (J_psi w)))) := by
  intro I1 q DPhi' D2Phi' D3Phi'
  have hI1 : LinearMap.range DPhi' = I1 := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨J_psi x, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨J_psi.symm z, by simp [DPhi']⟩
  have hK1 : ∀ u : E, u ∈ LinearMap.ker DPhi' ↔ J_psi u ∈ LinearMap.ker DPhi0 := by
    intro u
    simp [LinearMap.mem_ker, DPhi']
  have hQ_zero : ∀ z : E, q (DPhi0 z) = 0 := by
    intro z
    exact (Submodule.Quotient.mk_eq_zero I1).mpr ⟨z, rfl⟩
  have hII : ∀ u v : E, q (D2Phi' u v) = q (D2Phi0 (J_psi u) (J_psi v)) := by
    intro u v
    show q (D2Phi0 (J_psi u) (J_psi v) + DPhi0 (Q_psi u v)) = _
    rw [map_add, hQ_zero, add_zero]
  have hK2_iff : ∀ v : E, v ∈ porteousKernel DPhi' D2Phi' ↔ J_psi v ∈ porteousKernel DPhi0 D2Phi0 := by
    intro v
    constructor
    · rintro ⟨hv1, hv2⟩
      refine ⟨(hK1 v).mp hv1, fun z hz => ?_⟩
      have hpre : J_psi.symm z ∈ LinearMap.ker DPhi' := by
        rw [hK1, J_psi.apply_symm_apply]; exact hz
      have hmem : D2Phi' (J_psi.symm z) v ∈ I1 := by
        rw [← hI1]; exact hv2 (J_psi.symm z) hpre
      have hq0 : q (D2Phi' (J_psi.symm z) v) = 0 :=
        (Submodule.Quotient.mk_eq_zero I1).mpr hmem
      rw [hII, J_psi.apply_symm_apply] at hq0
      exact (Submodule.Quotient.mk_eq_zero I1).mp hq0
    · rintro ⟨hv1, hv2⟩
      refine ⟨(hK1 v).mpr hv1, fun u hu => ?_⟩
      rw [hI1]
      have hmem : D2Phi0 (J_psi u) (J_psi v) ∈ I1 := hv2 (J_psi u) ((hK1 u).mp hu)
      have hq0 : q (D2Phi0 (J_psi u) (J_psi v)) = 0 :=
        (Submodule.Quotient.mk_eq_zero I1).mpr hmem
      rw [← hII u v] at hq0
      exact (Submodule.Quotient.mk_eq_zero I1).mp hq0
  have hK2str_iff : ∀ v : E,
      v ∈ strongPorteousKernel DPhi' D2Phi' ↔ J_psi v ∈ strongPorteousKernel DPhi0 D2Phi0 := by
    intro v
    constructor
    · rintro ⟨hv1, hv2⟩
      refine ⟨(hK1 v).mp hv1, fun z => ?_⟩
      have hmem : D2Phi' (J_psi.symm z) v ∈ I1 := by
        rw [← hI1]; exact hv2 (J_psi.symm z)
      have hq0 : q (D2Phi' (J_psi.symm z) v) = 0 :=
        (Submodule.Quotient.mk_eq_zero I1).mpr hmem
      rw [hII, J_psi.apply_symm_apply] at hq0
      exact (Submodule.Quotient.mk_eq_zero I1).mp hq0
    · rintro ⟨hv1, hv2⟩
      refine ⟨(hK1 v).mpr hv1, fun u => ?_⟩
      rw [hI1]
      have hmem : D2Phi0 (J_psi u) (J_psi v) ∈ I1 := hv2 (J_psi u)
      have hq0 : q (D2Phi0 (J_psi u) (J_psi v)) = 0 :=
        (Submodule.Quotient.mk_eq_zero I1).mpr hmem
      rw [← hII u v] at hq0
      exact (Submodule.Quotient.mk_eq_zero I1).mp hq0
  refine ⟨⟨strongPorteousKernel_le_porteousKernel DPhi0 D2Phi0,
    porteousKernel_le_ker DPhi0 D2Phi0⟩,
    ⟨hI1, hK1⟩, hII, ⟨hK2_iff, hK2str_iff, ?_⟩, ?_, ?_, ?_⟩
  · intro u
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨J_psi v, (hK1 v).mp hv, (hII u v).symm⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨J_psi.symm w, (hK1 _).mpr (by simpa using hw), ?_⟩
      rw [hII, J_psi.apply_symm_apply]
  · intro u v w hu hv hw
    have hu' := ((hK2str_iff u).mp hu).2
    have hv' := ((hK2str_iff v).mp hv).2
    have hw' := ((hK2str_iff w).mp hw).2
    have h1 : q (D2Phi0 (Q_psi u v) (J_psi w)) = 0 :=
      (Submodule.Quotient.mk_eq_zero I1).mpr (hw' (Q_psi u v))
    have h2 : q (D2Phi0 (Q_psi u w) (J_psi v)) = 0 :=
      (Submodule.Quotient.mk_eq_zero I1).mpr (hv' (Q_psi u w))
    have h3 : q (D2Phi0 (Q_psi v w) (J_psi u)) = 0 :=
      (Submodule.Quotient.mk_eq_zero I1).mpr (hu' (Q_psi v w))
    have h4 : q (DPhi0 (C_psi u v w)) = 0 := hQ_zero (C_psi u v w)
    show q (D3Phi0 (J_psi u) (J_psi v) (J_psi w) +
      D2Phi0 (Q_psi u v) (J_psi w) + D2Phi0 (Q_psi u w) (J_psi v) +
      D2Phi0 (Q_psi v w) (J_psi u) + DPhi0 (C_psi u v w)) = _
    simp only [map_add, h1, h2, h3, h4, add_zero]
  · intro J_chi Q_chi u v huv
    have hQchi : Q_chi (DPhi' u) (DPhi' v) = 0 := by
      rcases huv with hu | hv
      · rw [LinearMap.mem_ker.mp hu, map_zero, LinearMap.zero_apply]
      · rw [LinearMap.mem_ker.mp hv, map_zero]
    rw [hQchi, add_zero]
    show Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
      (J_chi (D2Phi0 (J_psi u) (J_psi v) + DPhi0 (Q_psi u v))) = _
    rw [map_add, map_add]
    have hmem : Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
        (J_chi (DPhi0 (Q_psi u v))) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨Q_psi u v, rfl⟩
    rw [hmem, add_zero]
  · intro J_chi Q_chi C_chi u v w hu hv hw
    have hu0 : DPhi' u = 0 := LinearMap.mem_ker.mp hu.1
    have hv0 : DPhi' v = 0 := LinearMap.mem_ker.mp hv.1
    have hw0 : DPhi' w = 0 := LinearMap.mem_ker.mp hw.1
    rw [hu0, hv0, hw0]
    simp only [map_zero, add_zero]
    have hu' := ((hK2str_iff u).mp hu).2
    have hv' := ((hK2str_iff v).mp hv).2
    have hw' := ((hK2str_iff w).mp hw).2
    have hkill : ∀ y ∈ I1, Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
        (J_chi y) = 0 := by
      rintro y ⟨z, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩
    have h1 := hkill _ (hw' (Q_psi u v))
    have h2 := hkill _ (hv' (Q_psi u w))
    have h3 := hkill _ (hu' (Q_psi v w))
    have h4 := hkill _ ⟨C_psi u v w, rfl⟩
    show Submodule.mkQ (LinearMap.range (J_chi.toLinearMap.comp DPhi0))
      (J_chi (D3Phi0 (J_psi u) (J_psi v) (J_psi w) +
        D2Phi0 (Q_psi u v) (J_psi w) + D2Phi0 (Q_psi u w) (J_psi v) +
        D2Phi0 (Q_psi v w) (J_psi u) + DPhi0 (C_psi u v w))) = _
    simp only [map_add, h1, h2, h3, h4, add_zero]

/-- **Continuous Function-Preserving Symmetry Lies in `K₂_str`**:
Any infinitesimal gauge-symmetry tangent `v0` satisfying `DPhi0 v0 = 0` and
`D2Phi0 w v0 = -DPhi0 (A0 w)` for all `w : E` lies unconditionally in `K₂_str`. -/
theorem continuous_gauge_symmetry_mem_K2_str
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (v0 : E) (A0 : E →ₗ[ℝ] E)
    (h_ker : DPhi0 v0 = 0)
    (h_gauge : ∀ w : E, D2Phi0 w v0 = -DPhi0 (A0 w)) :
    v0 ∈ strongPorteousKernel DPhi0 D2Phi0 := by
  refine ⟨LinearMap.mem_ker.mpr h_ker, fun w => ?_⟩
  refine ⟨-(A0 w), ?_⟩
  rw [map_neg, h_gauge w]

/-- **1-Jet Transversality Forces `K₂_str = {0}`**:
Under surjective `w ↦ II_w ∈ Hom(K₁, C₁)` with `C₁ ≠ {0}`, `strongPorteousKernel DPhi0 D2Phi0 = ⊥`. -/
theorem transversality_forces_K2_str_eq_bot
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (DPhi0 : E →ₗ[ℝ] F) (D2Phi0 : E →ₗ[ℝ] E →ₗ[ℝ] F)
    (hC1_nontriv : ∃ c : F ⧸ LinearMap.range DPhi0, c ≠ 0)
    (htransv : ∀ α : LinearMap.ker DPhi0 →ₗ[ℝ] (F ⧸ LinearMap.range DPhi0),
      ∃ w : E, ∀ v : LinearMap.ker DPhi0,
        Submodule.mkQ (LinearMap.range DPhi0) (D2Phi0 w v.1) = α v) :
    strongPorteousKernel DPhi0 D2Phi0 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv; by_contra hv_ne
  rcases hC1_nontriv with ⟨c, hc⟩
  let v_sub : LinearMap.ker DPhi0 := ⟨v, hv.1⟩
  have hv_sub_ne : v_sub ≠ 0 := fun h0 => hv_ne (congrArg Subtype.val h0)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Submodule.span ℝ ({v_sub} : Set (LinearMap.ker DPhi0)))
  let e := LinearEquiv.toSpanNonzeroSingleton ℝ (LinearMap.ker DPhi0) v_sub hv_sub_ne
  let α : LinearMap.ker DPhi0 →ₗ[ℝ] (F ⧸ LinearMap.range DPhi0) :=
    ((LinearMap.toSpanSingleton ℝ (F ⧸ LinearMap.range DPhi0) c).comp e.symm.toLinearMap).comp
      (Submodule.projectionOnto _ _ hQ)
  obtain ⟨w, hw⟩ := htransv α
  have hmem : Submodule.mkQ (LinearMap.range DPhi0) (D2Phi0 w v) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (hv.2 w)
  have hv_mem : v_sub ∈ Submodule.span ℝ ({v_sub} : Set (LinearMap.ker DPhi0)) :=
    Submodule.subset_span (Set.mem_singleton v_sub)
  have hproj : Submodule.projectionOnto _ _ hQ v_sub = ⟨v_sub, hv_mem⟩ :=
    Submodule.projectionOnto_apply_left hQ ⟨v_sub, hv_mem⟩
  have he1 : e 1 = ⟨v_sub, hv_mem⟩ := by
    ext
    simp [e]
  have hαv : α v_sub = c := by
    simp only [α, LinearMap.comp_apply, hproj, ← he1, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.toSpanSingleton_apply, one_smul]
  apply hc
  have hwc := hw v_sub
  rw [hαv] at hwc
  exact hwc.symm.trans hmem

end
end
end Paper.Chapters.Ch03_SingularFiltration.IntrinsicFiltration
