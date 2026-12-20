module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.PillarNecessity.XORSimultaneousStep

/-!
# `Paper.Library.CoherentFitting.PillarNecessity.SimultaneousXORTwoJetEscape`

Pure-Mathlib (`v4.35.0`), limit-free (`0 sorry`, `0` concrete activation tokens, `0` free sequence
premises) head-to-head `{±1}²` XOR escape (`simultaneous_two_layer_m2_xor_two_jet_escape`)
from `W₁(0) = 0`, where the linearized NTK tangent model is locked at risk `≥ log 2`.
-/

@[expose] public section
namespace Paper.Library.CoherentFitting.PillarNecessity.SimultaneousXORTwoJetEscape
open Paper.Library.Common.LinearAlgebra
open Paper.Definition.VanillaModels.TwoLayerM2Model
open Paper.Definition.TrainingAxioms.T2_CrossEntropyLosses

open Matrix
open scoped BigOperators Matrix
open Paper.Definition.ModelAxioms.M2_OrderKJetMotherWavelet
open Paper.Library.CoherentFitting.SpacetimeClosure.OrderKMotherWavelet
open Paper.Library.CoherentFitting.PillarNecessity.RMSNormWaveletSpikeImmunity
open Paper.Library.CoherentFitting.PillarNecessity.LazyNTKParityFreeze
open Paper.Library.CoherentFitting.PillarNecessity.OverlappingTwoLayerArrival
open Paper.Library.CoherentFitting.PillarNecessity.XORSimultaneousStep

noncomputable section
set_option autoImplicit false

def xorStepUVB (W : OrderKJetMotherWavelet) (z_2 c_lr η : ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let r_act := xorActRadius W
  let s := xorJetSign W z_2
  let u := p.1
  let v := p.2.1
  if (2 * u) ^ 2 < (W.h - r_act / 2) ^ 2 then
    let qA := logisticResidual (s * v * (W.σ (z_2 + 2 * s * u) - W.σ z_2))
    let u' := u + η * qA * v * symSecant W.σ W.h (z_2 + 2 * s * u)
    let v' := v + η * qA * s * (W.σ (z_2 + 2 * s * u) - W.σ z_2)
    (u', v', xorMeanBias W z_2 (xorDiagState W z_2 u' v' 0).W₁ (xorDiagState W z_2 u' v' 0).w₂)
  else
    let qM := logisticResidual ((v / 2) * (s * jet2 W.σ (2 * u) z_2))
    let u' := u + ((c_lr * η) / 4) * qM * v *
      (symSecant W.σ W.h (z_2 + 2 * s * u) - symSecant W.σ W.h (z_2 - 2 * s * u))
    let v' := v + (η / 4) * qM * (s * jet2 W.σ (2 * u) z_2)
    (u', v', xorMeanBias W z_2 (xorDiagState W z_2 u' v' 0).W₁ (xorDiagState W z_2 u' v' 0).w₂)

def xorSeqUVB (W : OrderKJetMotherWavelet) (z_2 δ_0 c_lr η : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, δ_0, 0)
  | t + 1 => xorStepUVB W z_2 c_lr η (xorSeqUVB W z_2 δ_0 c_lr η t)


end
end Paper.Library.CoherentFitting.PillarNecessity.SimultaneousXORTwoJetEscape
