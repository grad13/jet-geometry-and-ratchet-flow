module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletRatchetClosure
public import Paper.Library.CoherentFitting.SpacetimeClosure.TrajectoryCoreDischarge
public import Paper.Library.CoherentFitting.SpacetimeClosure.MultihopWaveletIgnition
public import Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure
public import Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCNonlazyWitness
public import Paper.Library.CoherentFitting.SpacetimeClosure.SpacetimeDualCoupling

/-!
# `Paper.Chapters.Ch15_SpacetimeRatchetClosure.SimultaneousSpacetimeClosure`

Chapter 15 (`\label{thm:ch10-autonomous-m2-cesgd}`):
End-to-End Arbitrary-Depth (`L = k + 2 ≥ 2`) Pure-`(M2)` Space–Time Coherent Fitting under
Unmodified Simultaneous Multi-Layer CE-SGD from Data-Blind Random Initialization:
multi-hop wavelet spatial ignition, horizon-free Frobenius drift discharge, Phase I (`0 → T_1`)
macroscopic Layer-1 ignition coupled with Phase II (`T_1 → τ_*`) Bregman trajectory discharge,
space × time dual-coupling plaquette closure, autonomous arrival, and universal `(M2)`
non-vacuity witnesses (`0 < σ_1`).
-/

namespace Paper.Chapters.Ch15_SpacetimeRatchetClosure.SimultaneousSpacetimeClosure

export Paper.Library.CoherentFitting.SpacetimeClosure.WaveletRatchetClosure
  (wavelet_ratchet_closure_witness)
export Paper.Library.CoherentFitting.SpacetimeClosure.WaveletRatchetClosure.OrderKJetMotherWavelet
  (wavelet_spatial_chain_closure wavelet_temporal_multilayer_closure)
export Paper.Library.CoherentFitting.SpacetimeClosure.TrajectoryCoreDischarge
  (simMultiCESGDTraj_frob_budget_of_ce_sum simMultiZTrace_all_layer_active_core_of_op_frob)
export Paper.Library.CoherentFitting.SpacetimeClosure.MultihopWaveletIgnition
  (simMultiBareInit_forward_rms_le simMultiBareInit_delta_alignment
   multihop_wavelet_spatial_ignition_prob)
export Paper.Library.CoherentFitting.SpacetimeClosure.BregmanTrajectoryDischarge
  (bregman_full_trajectory_discharge bregman_empirical_ce_trajectory_discharge
   bregman_binary_logistic_discharge m2_multistage_hidden_lipschitz_on_ball
   bareMLP_hidden_lipschitz_l2_on_ball simMulti_hidden_lipschitz_on_ball)
export Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure
  (bareMLPTwoPhaseCESGDTraj
   bareMLPTwoPhaseCESGDTraj_Wout_common_mode_conserved
   bareMLP_step1_nonlazy_ignition
   two_phase_nonlazy_full_trajectory_discharge
   bareMLP_spacetime_closure
   two_phase_nonlazy_full_trajectory_discharge_witness
   simMultiCESGDTraj_spacetime_closure_prob
   wavelet_spacetime_sufficiency_and_necessity
   wavelet_spacetime_universal_m2_witness)
export Paper.Library.CoherentFitting.SpacetimeClosure.GeneralNCNonlazyWitness
  (general_nc_two_phase_nonlazy_discharge_witness)
export Paper.Library.CoherentFitting.SpacetimeClosure.SpacetimeDualCoupling
  (simMultiCESGDStep_spatial_pairing_strict_elevation spacetime_plaquette_closure
   spacetime_dual_coupling_witness)

@[expose] public section
noncomputable section
set_option autoImplicit false



end
end
end Paper.Chapters.Ch15_SpacetimeRatchetClosure.SimultaneousSpacetimeClosure
