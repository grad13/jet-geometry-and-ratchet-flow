# Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks

[![Lean 4 Proofs Verified (0 sorry)](https://github.com/grad13/jet-geometry-and-ratchet-flow/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/grad13/jet-geometry-and-ratchet-flow/actions/workflows/lean_ci.yml) [![Package & Manifest Integrity Verified](https://github.com/grad13/jet-geometry-and-ratchet-flow/actions/workflows/companion_ci.yml/badge.svg)](https://github.com/grad13/jet-geometry-and-ratchet-flow/actions/workflows/companion_ci.yml)

**Author**: **Takuo Hamaguchi** (2026)

- **Main Monograph PDF (Books I–II, Chapters 1–18, 214 pp.)**: [`paper/main.pdf`](paper/main.pdf)
- **Companion Appendix A — Complete Mathematical Proofs (94 pp.)**: [`paper/appendix_proofs.pdf`](paper/appendix_proofs.pdf)
- **Companion Appendix B — 1:1 Lean 4 Formalization Ledger (22 pp.)**: [`paper/appendix_lean.pdf`](paper/appendix_lean.pdf)
- **Standalone 3-Layer Lean 4 Formalization (`336` modules, `4,731` declarations, Mathlib `v4.35.0`, `0 sorry`)**: [`lean/`](lean/)
- **Companion Series Paper**: *Why Does Deep Learning Generalize? Coherent Fitting* ([`arXiv:2612.13660`](https://arxiv.org/abs/2612.13660) · [`grad13/coherent-fitting`](https://github.com/grad13/coherent-fitting))
- **Release Mode**: Pure-theory mathematical monograph (`pure_theory: true`, zero GPU/Colab experiments)

---

## Abstract

What geometry do neural networks natively inhabit? Smooth-manifold calculus breaks down across activation kinks and unit symmetries, splitting learning into three apparent paradoxes: how discrete updates extract features across depth from blind randomness, why overparameterized networks generalize, and why the same architecture memorizes random labels effortlessly yet generalizes on structured tasks. Continuum limits—infinite width, infinitesimal steps, and uniform hypothesis suprema—fragment these questions by projecting away the finite-scale terms that drive learning.

This monograph develops a finite-scale theory without continuum limits across two books. Book I (Jet Geometry and Ratchet Flow) works directly at finite width, depth, step size, and sample size: discrete Jet Geometry shows how activation kinks and redundant neurons act as localized wavelets resolving multiscale data geometry, while Ratchet Flow shows how finite-step updates across layers and mini-batches lock signal subspaces irreversibly and self-quench once margins open. Coupling both proves that networks trained from data-blind random initialization extract shared structure and fold disconnected pockets before noise is memorized—yielding direct unseen-test error bounds along the learned trajectory without capacity suprema, escaping the curse of dimensionality on structured data, and reverting to memorization when structure is absent. Book II (Scale-Native Analysis) distills the pure algebra behind these proofs over commutative rings, log-tropical cones, and linear ordered fields—discrete cochain laws for kink-crossing and batch ordering, polyhedral operating windows for width, depth, and step size, and rational triangular invariants for irreversible cone compression—proved in full and machine-checked in Lean 4 (336 modules, 4,731 declarations, zero sorry).

---

## 1. Standalone Lean 4 Verification (`0 sorry`)

```bash
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake --fail-fast build Paper
```

---

## 2. Pure-Theory Release Scope (`pure_theory: true`)

This monograph is a pure mathematical and machine-checked Lean 4 release containing zero empirical scripts or GPU experiments. Companion empirical validation of the Redundancy-Tension ratchet across multi-layer `ReLU` and `tanh` networks is archived in [`grad13/coherent-fitting`](https://github.com/grad13/coherent-fitting).

---

## License & Attribution

© 2026 Takuo Hamaguchi. Manuscript and appendix PDFs (`paper/main.pdf`, `paper/appendix_proofs.pdf`, `paper/appendix_lean.pdf`) are licensed under **CC BY 4.0**. The Lean 4 formalization source code (`lean/`) is separately licensed under **Apache-2.0** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).

```text
Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks (Lean 4 Formalization)
Copyright 2026 Takuo Hamaguchi

This formalization accompanies the monograph "Jet Geometry and Ratchet Flow: A Scale-Native Analysis of Neural Networks" by Takuo Hamaguchi (2026). Any redistribution or derivative work must retain this attribution notice, and academic or technical works referencing this code should cite the monograph DOI.
```
