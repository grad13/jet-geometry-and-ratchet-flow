module

/-
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi
SPDX-License-Identifier: Apache-2.0

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (paper.pdf, appendix_proofs.pdf, appendix_lean.pdf) are licensed under CC BY 4.0. The Lean 4 formalization source code is separately licensed under Apache-2.0 (see LICENSE and NOTICE in the source archive).
-/

public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.SecantJetAgreement
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.MinibatchPoincareVariance
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.OneStepExpectedDescent
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.PerturbedDescentLemmas
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.PerturbedPathwiseDischarge
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.MinibatchRatchetEnclosure
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.WitnessStepSelection
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.WitnessFourSampleAlgebra
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.WitnessWallTwoGeometry
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.OneStepExpectedWitness
public import Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomy.RatchetEnclosureWitness

/-!
# `Paper.Library.CoherentFitting.RatchetEnclosure.MinibatchHolonomyBridge`

Thin modular facade re-exporting all Rock 4b (exact pointwise slope agreement & ReLU crease carry)
and Rock 5 (`1 ≤ B ≤ N` without-replacement mini-batch CE-SGD ratchet enclosure & universal
`(M2)` strict sub-batch witnesses) submodules under `MinibatchHolonomy.*`.
-/
