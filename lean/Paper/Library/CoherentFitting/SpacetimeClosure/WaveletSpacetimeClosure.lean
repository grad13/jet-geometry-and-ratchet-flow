module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.TwoPhaseTraj
public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.HidGradDriftBound
public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.StepOneIgnition
public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.TwoPhaseDischarge
public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.ProbabilisticClosure
public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.WitnessBinaryCoercivity
public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.WitnessPhaseOneInit
public import Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetime.UniversalM2Witness

/-!
# `Paper.Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure`

Facade re-exporting all submodules under `WaveletSpacetime.*`.
-/
