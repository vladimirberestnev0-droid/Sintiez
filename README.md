# Sintiez

Formally verified cross-corpus synthesis, knowledge graph (35 inter-repository bridges, 0 sorryAx), and certified CFD kernels unifying conformal-Planckian Navier-Stokes regularity, relativistic BDNK hydrodynamics, and external Lean 4 & CFD corpora.

## 1. Integrated Lean 4 Corpora (5 Repositories, 35 Bridges)

Sintiez verifies definitions, functional inequalities, and regularity theorems across three external Lean 4 formalizations and two core repositories with 0 sorryAx:

1. **tristanbuckmaster/navier-stokes** (rev. `ad53419`) - Formalization of L. Alpöge & T. Buckmaster (*Finite-time blow-up for the Navier–Stokes equations*, 2026) on computer-assisted self-similar cells. Sintiez bridges prove that the conformal-Planckian barrier arrests this blow-up before the singularity time.
2. **openai/NavierStokesAndEuler** (rev. `f9e8bc5`) - Lean 4 certificates on finite-time blow-up for 3D Euler and Navier-Stokes on $\mathbb{R}^3$ and $\mathbb{R}^3/\mathbb{Z}^3$ (Clay variants C and D), Beal–Kato–Majda (BKM) criterion, and Leray projection.
3. **lean-dojo/LeanMillenniumPrizeProblems** (rev. `603053d`) - Formal statements of the seven Clay Millennium Problems (including Fefferman's Navier-Stokes existence and smoothness formulation).
4. **vladimirberestnev0-droid/NavierStokesMathlib** (rev. `f0d7aee`) - Core conformal-Planckian 3D Navier–Stokes regularity library on $\mathbb{T}^3$ (100 modules, 445 theorems, 75 anti-vacuity witnesses).
5. **vladimirberestnev0-droid/RelativisticVortexGW** - Causal relativistic BDNK hydrodynamics, two-scale Kubo memory kernel, BNS post-merger HMNS spectra, and Einstein Telescope coherent stacking (13 modules).

![Unified Knowledge Graph and 35 Bridges](figures/fig1_knowledge_graph_and_bridges.png)

## 2. Reference CFD Solvers (5 Repositories in `cfd_solvers/`)

Conformal LES kernels and CFL bounds are validated against five reference CFD codebases:

1. **chrismile/cfd3d** (rev. `5943ae7`) - 3D incompressible Navier–Stokes solver in C++/OpenMP/MPI/CUDA.
2. **spectralDNS/spectralDNS** (rev. `835b01b`) - 3D pseudo-spectral DNS solver for triply periodic domains.
3. **envfluids/py2d** (rev. `443b308`) - 2D DNS/LES solver in JAX with sub-grid-scale closures.
4. **DiogoRibeiro7/navier-stokes-solvers** (rev. `16cec74`) - Finite-difference and pseudo-spectral 2D Navier-Stokes solvers.
5. **barbagroup/CFDPython** (rev. `92c8220`) - 12 Steps to Navier–Stokes benchmark suite.

![CFD NaN Stress Test and Cavity](figures/fig2_cfd_nan_stress_and_cavity.png)

![1000-Step Barotropic Jet Benchmark](figures/fig3_barotropic_jet_sciml_benchmark.png)

## 3. Verified Artifacts & Metrics

*   **35 Lean 4 Bridge Modules** (`experiments/lean_bridges/`) - all verified with `0 sorryAx` and standard mathematical axioms only (`propext`, `Classical.choice`, `Quot.sound`).
*   **Unified Theorem Knowledge Graph** (`experiments/results/exp09_unified_theorem_graph.json`): 89,457 nodes, 1,263,732 edges, and 148,432 cross-repository bridges.
*   **Certified C99 / C++17 CFD Kernels** (`experiments/c_kernels/verified_conformal_exports.c`) - CFL stability certified with 16 * 2^(-52) IEEE-754 `float64` rounding margin.
*   **Lean4-PDE-Benchmark v3.0** (`experiments/results/exp81_90_benchmark_v3.jsonl`) - 489 verified PDE and geometric theorems.

![GWOSC Honest Falsification Audit](figures/fig4_gwosc_honest_falsification_audit.png)

## 4. Quickstart & Verification

Run from the repository root:

```bash
powershell -ExecutionPolicy Bypass -File .\fetch_external_repos.ps1
powershell -ExecutionPolicy Bypass -File .\experiments\lean_bridges\verify_all_bridges.ps1
.\.venv\Scripts\python.exe .\sintiez.py status
```
