# Sintiez — Experiments, Formal Bridges & Computational Benchmarks (Directions 1–100)

## Structure of `experiments/`

### 1. `lean_bridges/` — 35 Verified Lean 4 Bridge Modules (0 `sorryAx`, 0 linter warnings)

All 35 inter-repository bridges are verified via `lake env lean` and `#print axioms` across the 5 integrated Lean 4 corpora (`tristanbuckmaster/navier-stokes` rev. `ad53419`, `openai/NavierStokesAndEuler` rev. `f9e8bc5`, `lean-dojo/LeanMillenniumPrizeProblems` rev. `603053d`, `vladimirberestnev0-droid/NavierStokesMathlib` rev. `f0d7aee`, and `vladimirberestnev0-droid/RelativisticVortexGW`), relying strictly on `[propext, Classical.choice, Quot.sound]`.

### 2. `c_kernels/` — Certified C99/C++17 Kernels for CFD Solvers

- `verified_conformal_exports.c` — exported C99 kernel for `\varphi^2(|\omega\|2)` and certified CFL time-step `ns_eval_safe_dt`.
- `cfd3d_conformal_adapter.hpp` and `cfd3d_uvw_conformal.patch` — C++17 adapter for the staggered MAC grid of `chrismile/cfd3d` (rev. `5943ae7`).

### 3. `results/` — Reports, Datasets & Visualizations (Clusters I–X)

- `FINAL_REPORT_100.md` — complete technical report across all 100 research directions.
- `exp04_constants_registry.md` — registry of **1,085 declarations** of functional inequalities across the Lean 4 corpora.
- `exp09_unified_theorem_graph.json` — unified dependency graph (**89,457 nodes**, **1,263,732 edges**, **148,432 cross-repository bridges**).
- `exp10_axiom_audit.md` — axiom and `sorryAx` audit across all integrated Lean 4 corpora (`0` sorryAx across all 35 bridges, `NavierStokesMathlib`, and `RelativisticVortexGW`).
- `exp13_15_nan_stress.json` — 32x32 coarse-grid stress test (`\nu = 10^{-6}`) validating `ConformalLESStabilizer` (600/600 steps without NaN).
- `exp81_90_benchmark_v3.jsonl` — **Lean4-PDE-Benchmark v3.0** (**489 verified PDE and geometric theorems**).
- `exp92_vortex_reconnection_3d.zarr` and `exp93_vortex_core_3d.png` — 3D vortex reconnection fields and visualization.
- `paper_metrics_autogen.tex` — auto-generated LaTeX summary table of key metrics.

## Quickstart from `C:\Users\WB\Desktop\Sintiez`

```powershell
.\.venv\Scripts\python.exe .\sintiez.py status
.\.venv\Scripts\python.exe .\sintiez.py verify-lean
.\.venv\Scripts\python.exe .\sintiez.py paper-tables
```
