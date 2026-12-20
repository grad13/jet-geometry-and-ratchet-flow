module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BalancedScaleRegime
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.OuterProductProbability
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.BregmanCELoewnerCone
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeLemmas
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhasePhaseOneInduction
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseDischargeCore
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.IgnitedShellClosure
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.FlagshipWallTwoBridge
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.FlagshipRatchetCorollary
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.UnifiedOuterProbCorollary
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.ArbitraryDiameterWitness
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseNonvacuousData
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.TwoPhaseNonvacuousWitness
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.OuterProbEnclosureEntry
public import Paper.Chapters.Ch16_RatchetEnclosure.EndToEnd.EndToEndDependencyClosure

/-!
# `Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure`

Thin modular facade re-exporting all Chapter 15–16 end-to-end ratchet enclosure submodules under
`Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure`, together with Rock 4b and Rock 5
bridges re-exported from `MinibatchHolonomyBridge`.
-/

namespace Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure

export Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge
  (symmetric_secant_slope_c21_o_h_sq
   symmetric_secant_slope_c11_o_h
   relu_symmetric_secant_exact_subgradient_off_crease
   relu_symmetric_secant_crease_bounds_and_carry
   slope_vs_discrete_jet_gradient_discrepancy
   slope_vs_discrete_jet_gradient_smooth_jm2_o_h_sq
   slope_vs_discrete_jet_gradient_relu_crease_carry
   minibatch_readout_poincare_variance_bound
   minibatch_one_step_expected_ce_descent
   minibatch_ce_Wout_common_mode_conserved
   perturbed_minibatch_bregman_ce_trajectory_discharge
   minibatch_cesgd_valley_poincare_ratchet_enclosure
   minibatch_one_step_expected_ce_descent_strict_subbatch_witness
   minibatch_cesgd_strict_subbatch_witness)

end Paper.Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure
