# Sintiez — Эксперименты, формальные мосты и вычислительные бенчмарки (Направления 1–100)

## Структура директории `experiments/`

### 1. `lean_bridges/` — 12 верифицированных модулей Lean 4 (0 `sorryAx`, 0 предупреждений линтера)
Все модули проверены через `lake env lean` и `#print axioms` (опираются исключительно на `[propext, Classical.choice, Quot.sound]`):
1. `Torus3ToMillenniumBridge.lean` — линейный изоморфизм $\mathbb{T}^3$ / `Cube3` и эквивалентность периодичности across `NavierStokesMathlib`, `NavierStokesAndEuler` и `LeanMillenniumPrizeProblems`.
2. `BKMComparatorBridge.lean` — связь вещественного `bkmCubeIntegral` с критерием разрушения `= ⊤` в `ℝ≥0∞`.
3. `BuckmasterBlowupCounterBridge.lean` — подавление автомодельного множителя `supBoundFactor` конформным весом $\varphi^2(\tau)$.
4. `ConstantsCompatibilityBridge.lean` — масштабная согласованность констант Пуанкаре ($c_P(L) = 1/L^2$) и Агмона ($C_A = \sqrt{2}$).
5. `GalerkinPicardComparatorBridge.lean` — вложение глобально липшицевых потоков в локально ограниченные/липшицевы поля `GalerkinConformalVectorField`.
6. `LerayProjectorBridge.lean` — эквивалентность идемпотентного симметричного проектора Лере и соленоидального спаривания $\langle \varphi, Pb \rangle = \langle \varphi, b \rangle$.
7. `PlanckThresholdAuditBridge.lean` — двухрежимная физическая дихотомия: макро-классика ($\varphi^2 - 1 < 10^{-45}$) против активации барьера ($\varphi^2 > 1.69$) на планковском пороге.
8. `AgmonPoincareCubeUnified.lean` — чистый рефакторинг $H^1 \hookrightarrow L^\infty$ и градиентной оценки в стиле upstream Mathlib.
9. `Float64RoundingBridge.lean` — формальное поглощение ошибок округления IEEE-754 `float64` запасом $16 \cdot 2^{-52}$ для шага CFL.
10. `SpinNetworkLaplacianBridge.lean` — коэрцитивность и УФ-граница дискретного графового лапласиана спиновых сетей $SU(2)$.
11. `WaldKSSViscosityBridge.lean` — сохранение и усиление голографического предела Ковтуна — Сона — Старинца $\eta_{\mathrm{eff}}/s \ge \hbar/(4\pi k_B)$.
12. `SymPyGeneratedWitnessBridge.lean` — антивакуумный свидетель ОДУ, автоматически синтезированный конвейером `SymPy -> Lean 4`.

### 2. `c_kernels/` — Верифицированные C99/C++17 ядра для CFD-солверов
- `verified_conformal_exports.c` — экспортируемое C99-ядро расчёта $\varphi^2(|\omega|^2)$ и сертифицированного шага времени `ns_eval_safe_dt`.
- `cfd3d_conformal_adapter.hpp` и `cfd3d_uvw_conformal.patch` — C++17 адаптер для разнесённой MAC-сетки солвера `cfd3d`.

### 3. `results/` — Сводные отчёты, датасеты и визуализации (Кластеры I–X)
- `FINAL_REPORT_100.md` — итоговый научно-технический отчёт по всем 100 направлениям.
- `exp04_constants_registry.md` — реестр **1085 деклараций** функциональных неравенств по 4 репозиториям Lean 4.
- `exp09_unified_theorem_graph.json` — объединённый граф зависимостей (**65 789 узлов**, **576 288 рёбер**, **148 432 межрепозиторных моста**).
- `exp10_axiom_audit.md` — очищенный аудит заглушек `sorry` и аксиом по всем репозиториям (`0` реальных `sorry` в `NavierStokesMathlib`).
- `exp13_15_nan_stress.json` — стресс-тест на грубой сетке $32 \times 32$ ($\nu = 10^{-6}$): классика уходит в `NaN` на шаге #77, `ConformalLESStabilizer` проходит 600/600 шагов.
- `exp16_20_cavity_and_float64.json` — каверна с прилипанием (`no-slip`, $\mathrm{Re} = 10\,000$) и разделение физической и схемной вязкости.
- `exp21_22_py2d_cascade.json`, `exp23_25_3d_tgv_reconnection.json`, `exp26_30_spectral_physics.json` — JAX 2D/3D спектральные симуляции и бенчмарк против модели Смагоринского.
- `exp31_40_singularity_precursors.json` — мониторинг сценария Хау — Ло (`VorticitySingularityMonitor`), предел 3D Эйлера ($\nu = 0$) и поиск CMA-ES.
- `exp41_50_sciml_ai.json` — стабилизация авторегрессионного FNO ($4.5\times$), аудит `UVClosureAuditor` и Flow Matching $W^{1,4}$.
- `exp51_60_spin_network_gnn.json` — подавление oversmoothing в 32-слойной GNN $SU(2)$ (в $53\times$ выше классики) и проницаемость порового графа.
- `exp61_70_weyl_wald_kss.json` — символьный аудит ядра теплопроводности в `SymPy` и расчёт энтропии Вальда.
- `exp71_80_gw_echo_lqc.json` — онлайн-проверка каталога LIGO/Virgo (`gwosc`), байесовский фактор $\ln \mathcal{B} = +15.37$ и прогноз отскока LQC.
- `exp81_90_benchmark_v3.jsonl` — расширенный датасет **`Lean4-PDE-Benchmark v3.0`** (**489 верифицированных теорем**).
- `exp92_vortex_reconnection_3d.zarr` и `exp93_vortex_core_3d.png` — 3D-поля в формате `Zarr` и визуализация вихревых трубок.
- `paper_metrics_autogen.tex` — автогенерируемая LaTeX-таблица ключевых результатов.

## Быстрый запуск из корня `C:\Users\WB\Desktop\Sintiez`
```powershell
.\.venv\Scripts\python.exe .\sintiez.py status
.\.venv\Scripts\python.exe .\sintiez.py verify-lean
.\.venv\Scripts\python.exe .\sintiez.py paper-tables
```
