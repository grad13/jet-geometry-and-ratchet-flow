# `Paper` — 3-Layer Lean 4 Formalization (`Jet Geometry and Ratchet Flow`)

Standalone pure-Mathlib (`v4.35.0`), limit-purged (`0 sorry`, `0 admit`, `0 native_decide`, standard 3 axioms `propext`, `Classical.choice`, `Quot.sound` only; `336` modules under `Paper/`, `337` including `Paper.lean`, `4,731` axiom-checked declarations) Lean 4 formalization of *Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks* (Takuo Hamaguchi, 2026), aligned 1-to-1 with the 2-Book (Parts I–IV in Book I; Chapters 15–17 in Book II), 18-Chapter + Appendix A monograph structure.

## Quick Verification

```bash
lake build Paper
```

## Strict One-Way 3-Layer DAG (`Paper.Definition` → `Paper.Library` → `Paper.Chapters`)

### Layer 1 — `Paper/Definition/` (`8` modules)
Pure monograph axioms (`(M1)–(M2)`, `(T1)–(T2)`) and concrete vanilla model settings:
- `ModelAxioms/`: `M1_RedundantJetFiber`, `M1_HingePrimitives`, `M2_OrderKJetMotherWavelet`
- `TrainingAxioms/`: `T1_DataLaplacian`, `T2_BregmanMarginLoss`, `T2_CrossEntropyLosses`
- `VanillaModels/`: `VanillaModel`, `TwoLayerM2Model`

### Layer 2 — `Paper/Library/` (`212` modules across 6 strict 1-way pillars)
- `Common/` (`7`): `LinearAlgebra`, `GramLoewner`, `ElementaryExpBounds`, `RationalLyapunovCone`, `SchurLDLTAlgebra`, `SchurRationalMatrixLemmas`, `SchurSandwichAMGM`
- `JetGeometry/` (`8`): Part I — Discrete Jet Algebra, Singular Filtrations, Metric Birth, Information Geometry
- `HarmonicLaplacian/` (`12`): Part II — Dual Plancherel Frames, Jet Mother Wavelets, Redundancy Tension, Data-DAG & Wavelet Packets
- `RatchetFlow/` (`29`): Part III — `Semigroupoid/`, `GrassmannAMGM/`, `HyperbolicCoupled/` (incl. `EulerEqualRateCore`), `ConesAndBregman/` (pure linear/tensor algebra matching Table `tab:continuum-limit-correspondence`)
- `CoherentFitting/` (`148`): Part IV — `SpectralAndHinges/`, `RandomEnsemble/` (incl. `SharpOpNormFour`), `SpacetimeClosure/` (incl. `Core/`, `WaveletSpacetime/`, `GeneralNCWitness/`, `EpochHolonomySecondJetAlly`, `EpochHolonomySecondJetWitness`, `MultimodalHypercubeCore`, `NoisyHypercubeBessel`), `RatchetEnclosure/` (incl. `MinibatchHolonomy/`, `PopulationMomentClosure`, `BoundedDispersionHoeffding`), `PillarNecessity/` (incl. `BinaryXORTreeCore`)
- `LimitPurged/` (`8`): Part V — Limit-Purged Calculus, Scaling Rigidity and Quarantine (`PolarityCycleRigidity`, `DyadicScalingWindow`), Discrete Lévy Area (`DiscreteChenHolonomy`, `EpochPartitionLevyArea`), Forgetful Projection Separation (`ForgetfulProjection`, `SingularStratumProjection`, `ContinuumSeparationCore`)

### Layer 3 — `Paper/Chapters/` (`116` modules, 1-to-1 with `paper/main.tex`)
- **Part I**: `Ch02_SecondJetAlgebra/`, `Ch03_SingularFiltration/`, `Ch04_ThirdJetCascades/`, `Ch05_InfoGeoDuality/`
- **Part II**: `Ch06_DualPlancherel/`, `Ch07_MotherWavelets/`, `Ch08_Uncertainty/`, `Ch09_DataLaplacians/`
- **Part III**: `Ch10_RatchetSemigroup/`, `Ch11_GrassmannianMatrixAMGM/`, `Ch12_HyperbolicCoupledAlignment/`, `Ch13_BilateralConesBregmanQuenching/`
- **Part IV**: `Ch14_CrossHessianSpectralDepth/`, `Ch15_SpacetimeRatchetClosure/` (incl. `UnfrozenEulerRatchetClosure`, `MultimodalPowerFolding`), `Ch16_RatchetEnclosure/` (incl. `EndToEnd/`, `MasterCompositionTheorem`, `MasterCompositionWitness`, `CValleyAnisotropicEnclosure`, `ContinuousMeasureValleyEnclosure`), `Ch16b_DimensionalCollapse/` (incl. `BinaryXORTreeBoundary`), `Ch17_NecessitySufficiency/`
- **Part V**: `Ch18_LimitPurgedCalculus/` (`ScalingRigidityQuarantine`, `DiscreteContinuousSeparation`, `EmergentLimitPurged`, `ForgetfulProjectionSeparation`, plus polymorphic ordered-field toolkit `CarryCochainAlgebra`, `OrderedFieldBorelSchur`, `TropicalOperatingPolytopes`)
- **Appendix**: `AppA_SupportingLemmas/` (Lemmas A.1–A.24)

All chapter theorems use number-free semantic identifiers aligned with Appendix B of the monograph.

## General `(N, C)` Ch. 15–17 Closure & End-to-End Composition Highlights

- `Chapters.Ch16_RatchetEnclosure.MasterCompositionTheorem` & `MasterCompositionWitness`:
  Shared-architecture end-to-end Stages 0–3 composition (`master_ratchet_enclosure_composition`) and multi-layer nonlinear `unitRamp` instantiation witness (`master_nonlinear_multiwidth_witness`).
- `Chapters.Ch15_SpacetimeRatchetClosure.UnfrozenEulerRatchetClosure` (over `Library.RatchetFlow.HyperbolicCoupled.EulerEqualRateCore`):
  Exact `1:1` equal-rate homogeneous ReLU Euler contraction and macroscopic-ball closure (`two_layer_homogeneous_relu_euler_contraction_and_equal_rate_closure`), end-to-end `1:1` macroscopic-ball test enclosure (`equal_rate_relu_macroscopic_ball_test_enclosure`, re-exported in `MasterCompositionTheorem`), decoupled `(h_jet, h_back)` + Phase-Ib unfrozen Ratchet closure (`decoupled_stencil_phase1b_unfrozen_ratchet_closure`), and bounded non-homogeneous quadratic majorizer / opposing-pair step ceiling converse (`bounded_nonhomogeneous_quadratic_step_ceiling_converse`).
- `Chapters.Ch15_SpacetimeRatchetClosure.MultimodalPowerFolding` (over `Library.CoherentFitting.SpacetimeClosure.{MultimodalHypercubeCore, NoisyHypercubeBessel}`):
  Exact ReLU symmetric-secant second-jet curvature (`relu_symSecant_exact_second_jet_curvature`), zero-centroid `2^P` hypercube linear failure (`multimodal_hypercube_zero_centroid_and_linear_failure`), noisy `x_perp ≠ 0` two-point curved-secant and exact Rademacher power amplification folding `2^P` pockets in `(d, 2^P)`-free samples with rank-1 Gram floor (`rademacher_curved_secant_power_amplification`, `rademacher_power_amplification_folds_exp_valleys`, `foldedHypercubeNet_rank1_gram_floor`, `silu_curved_secant_folding_witness`), and Era-1 coarse self-quenching to Era-2 fine folding handoff (`coarse_quench_to_fine_curved_power_folding_handoff`, `coarse_quench_to_fine_power_folding_handoff`).
- `Chapters.Ch16b_DimensionalCollapse.BinaryXORTreeBoundary` (over `Library.CoherentFitting.PillarNecessity.BinaryXORTreeCore`):
  Depth-`L` binary XOR tree linear local tables (`4(d-1)` / `4d-2`) yet global full-parity impossibility (`binary_xor_tree_linear_tables_yet_full_parity_impossibility`), two-stage staircase Data-DAG discharge (`staircase_exposed_dag_two_stage_discharge`), and necessary-and-sufficient dichotomy (`staircase_exposed_dag_vs_xor_tree_dichotomy`).
- `Library.CoherentFitting.SpacetimeClosure.WaveletSpacetimeClosure` (facade over `WaveletSpacetime/{HidGradDriftBound, ProbabilisticClosure, StepOneIgnition, TwoPhaseDischarge, TwoPhaseTraj, UniversalM2Witness, WitnessBinaryCoercivity, WitnessPhaseOneInit}`):
  Two-phase non-lazy trajectory discharge, probabilistic arbitrary-depth spacetime closure, and universal `(M2)` witnesses.
- `Library.CoherentFitting.SpacetimeClosure.BareMLPMultiClassModel`, `GeneralNCDataLaplacianWiring`, `BregmanTrajectoryDischarge`, `GeneralNCNonlazyWitness`, `EpochHolonomySecondJetAlly`, `EpochHolonomySecondJetWitness`:
  Standard bare multiclass MLP parameterization, valley-contrast orthogonal 3-split, Poincaré absorption, and non-frozen epoch holonomy closure (`ηEp = 1/2^19`, `L_g = 92`).
- `Library.CoherentFitting.RandomEnsemble.MultihopMultiClassIgnition`, `RatchetEnclosure.Wall2IntraCellClosure`, `RatchetEnclosure.MinibatchHolonomyBridge`, `Chapters.Ch16_RatchetEnclosure.EndToEndRatchetEnclosure`:
  Multi-class `$t = 0$` multi-hop Rademacher pullback concentration, scale-invariant SNR risk ceiling, without-replacement mini-batch CE-SGD enclosure, and unified Ch. 15–16 end-to-end integration (`BregmanCELoewnerCone`, `OuterProbEnclosureEntry`, `EndToEndDependencyClosure`, `PhaseOneSPDDriftLoewner`).

## License & Attribution

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (`paper.pdf`, `appendix_proofs.pdf`, `appendix_lean.pdf`) are licensed under **CC BY 4.0**. The Lean 4 formalization source code is separately licensed under **Apache-2.0** (see `LICENSE` and `NOTICE` in the source archive).

```text
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.
```
