# Каталог формальных мостов (`SintiezBridges34` — 34 модуля, 156 деклараций)

Все модули в этой директории верифицированы в **Lean 4 / Mathlib** без `sorryAx` и пользовательских аксиом (используются исключительно стандартные аксиомы `propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Стыковка пространств, констант и базовых операторов (6 модулей)
Связывают определения и нормировки между `NavierStokesMathlib`, `NavierStokesAndEuler` и `LeanMillenniumPrizeProblems`.

1. **`Torus3ToMillenniumBridge.lean`** (Bridge #1) — линейный изоморфизм `Fin 3 → ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)` и эквивалентность периодичности на единичном кубе (`interface_bridge_periodic_unit_cube`).
2. **`BKMComparatorBridge.lean`** (Bridge #2) — связь вещественного интеграла Била — Като — Майды `bkmCubeIntegral` с расширенным интегралом Лебега `ENNReal` (`finite_bkmCubeIntegral_prevents_comparator_blowup`).
3. **`ConstantsCompatibilityBridge.lean`** (Bridge #4) — согласование констант Пуанкаре $c_P(L) = 1/L^2$, Агмона $C_A = \sqrt{2}$ и оболочек ряда Эпштейна $54/n^2$.
4. **`GalerkinPicardComparatorBridge.lean`** (Bridge #5) — конструктивное вложение глобально липшицевых потоков в локально ограниченные поля `GalerkinConformalVectorField` (`lipschitzWith_implies_galerkinConformalVectorField`).
5. **`LerayProjectorBridge.lean`** (Bridge #6) — эквивалентность идемпотентного симметричного проектора Лере и соленоидального спаривания Гильберта, ортогональность градиентного остатка (`gradient_remainder_orthogonal_to_leray_range`).
6. **`AgmonPoincareCubeUnified.lean`** (Bridge #8) — вывод чистых градиентных и $H^1$-оценок $L^\infty$-нормы из неравенств Агмона и Пуанкаре (`agmon_poincare_pure_gradient_linfty_bound`, `agmon_h1_sobolev_linfty_bound`).

---

## 2. Подавление сингулярностей Бакмастера — Алпёге и предел $\kappa \to 0^+$ (5 модулей)
Контр-анализ автомодельных сценариев взрыва (`buckmaster-navier-stokes`) и доказательство непрерывной сходимости к классическим уравнениям Навье — Стокса.

7. **`BuckmasterBlowupCounterBridge.lean`** (Bridge #3) — строгое сжатие оценки амплитуды ячеек `buckmasterSupBoundFactor` конформным весом $\varphi^2(\tau)$ и совместимость с гармоническим весом $(|m| + 1/2)^2$.
8. **`BuckmasterOrbitalSuppressionBridge.lean`** (Bridge #14) — $O(3)$-инвариантность барьера и подавление неустойчивых спектральных мод $\beta > 0$ дихотомии Бакмастера до достижения $T^* = 1$ (`conformal_viscosity_exceeds_unstable_exponent`).
9. **`ConformalSelfSimilarArrestBridge.lean`** (Bridge #15) — подавление коллапса диссипацией четвёртой степени (`quartic_dissipation_arrests_blowup`), различие вязких операторов при $\kappa > 0$ и $\kappa = 0$ и расщепление интеграла Бохнера.
10. **`ConformalEnstrophyODEBridge.lean`** (Bridge #16) — вывод дифференциального неравенства энстрофии четвёртой степени на торе $\mathbb{T}^3$ через связку Пуанкаре — Гёльдера и неравенство Юнга.
11. **`ConformalGronwallConvergenceBridge.lean`** (Bridge #17) — сходимость возмущения $E(T) = \Vert u_\kappa(T) - u_0(T)\Vert^2 < \varepsilon$ при $\kappa \to 0^+$ через лемму Гронуолла (`conformal_limit_vanishes_as_kappa_zero`, `gronwall_perturbation_without_g_min`).

---

## 3. 3D-функциональный анализ, вложения Соболева и сквозное замыкание PDE (12 модулей)
Полная цепочка вывода глобального затухания энстрофии $dW^2/dt < 0$ в трёхмерном пространстве без предположения о малости начальных данных.

12. **`EnstrophyEnergyBalanceBridge.lean`** (Bridge #13) — связь убывания классической кинетической энергии с усиленной диссипацией конформной энстрофии (`conformal_enstrophy_dissipation_dominates_classical`).
13. **`ConformalStretchingAbsorptionBridge.lean`** (Bridge #18) — поглощение 3D-растяжения вихрей по Юнгу ($p=4, q=4/3$) и глобальный арест энстрофии шестой степени при $\kappa > 27 C_L^4 / (32 c_{\text{Sob}} \nu^4)$ (`sextic_dissipation_arrests_3d_stretching`).
14. **`ConformalLGNStretchingBridge.lean`** (Bridge #19) — сборка 3D-оценки Ладыженской — Гальярдо — Ниренберга с точными дробными степенями `Real.rpow` (`derive_3d_lgn_stretching_from_holder_sobolev`).
15. **`ConformalL3SobolevBridge.lean`** (Bridge #20) — вывод $L^3$-интерполяции завихрённости через вложение $H^1(\mathbb{T}^3) \hookrightarrow L^6(\mathbb{T}^3)$ (`derive_l3_interp_from_l2_l6_sobolev`).
16. **`ConformalTripleHolderBridge.lean`** (Bridge #21) — трёхфакторное неравенство Гёльдера ($1/2 + 1/6 + 1/3 = 1$) для интегралов Лебега `∫⁻` (`derive_triple_lintegral_holder_2_6_3`).
17. **`ConformalCalderonZygmundBridge.lean`** (Bridge #22) — объединение оценки Кальдерона — Зигмунда $\Vert D^2 u\Vert_2 \le \Vert \nabla \omega\Vert_2$ и интерполяции с константой $C_L = C_{\text{Sob}}^{3/2}$ (`end_to_end_3d_stretching_chain_gives_lgn`).
18. **`ConformalLebesgueInterpBridge.lean`** (Bridge #23) — интерполяция Лебега $\Vert f\Vert_3 \le \Vert f\Vert_2^{1/2}\Vert f\Vert_6^{1/2}$ через сопряжённые показатели $p = 4/3, q = 4$ (`derive_lebesgue_l3_interp_from_l2_l6`).
19. **`ConformalFourierPlancherelBridge.lean`** (Bridge #24) — 3D фурье-изометрия Планшереля $\Vert D^2 u\Vert_2^2 = \Vert \nabla \omega\Vert_2^2$ для бездивергентных полей из тождества Лагранжа (`plancherel_hessian_eq_grad_vorticity_modes`).
20. **`ConformalLoomisWhitneySobolevBridge.lean`** (Bridge #25) — вывод вложения Соболева $H^1(\mathbb{T}^3) \hookrightarrow L^6(\mathbb{T}^3)$ с явной константой $((8L^{3/2})/3^{3/2})^{1/3}$ через 3-переменное AM–GM и проекции Лумиса — Уитни.
21. **`ConformalPDEBalanceAndDifferenceBridge.lean`** (Bridge #26) — вывод тождества баланса энстрофии из интегрирования по частям и ОДУ возмущений (`derive_pde_enstrophy_balance_from_ibp`, `derive_subcritical_difference_ode_from_pde`).
22. **`ConformalGradUSobolevBridge.lean`** (Bridge #27) — вложение Соболева для градиента скорости $\Vert \nabla u\Vert_6 \le C_{\text{Sob}} \Vert D^2 u\Vert_2$ и стыковка с фурье-изометрией (`compose_with_plancherel_gives_cz_sobolev`).
23. **`EndToEndPDEClosureBridge.lean`** (Bridge #31) — сквозная теорема перехода от `ℝ≥0∞`-интегралов Лебега через `ENNReal.toReal` к вещественному состоянию PDE и глобальному затуханию энстрофии $dW^2/dt < 0$ (`end_to_end_ennreal_integrals_imply_enstrophy_decay`).

---

## 4. Физические масштабы, квантовая гравитация, численная точность и фальсифицируемость (8 модулей)
Связь с голографией, квантовой геометрией, вычислениями `float64` и наблюдательными порогами в сверхтекучих жидкостях и гравитационных волнах.

24. **`PlanckThresholdAuditBridge.lean`** (Bridge #7) — двухрежимная дихотомия: сохранение классики на макромасштабах ($\varphi^2 - 1 < 10^{-45}$) и автоматическая активация регуляризации ($\varphi^2 > 1.69$) на планковском пороге.
25. **`Float64RoundingBridge.lean`** (Bridge #20 / Dir. 20) — сертификация запаса округления в 16 ULP в стандарте IEEE-754 `binary64` для шага времени `NS_DT_CERTIFIED = 9.504777e-3` с.
26. **`SpinNetworkLaplacianBridge.lean`** (Dir. 58) — неотрицательность энергии Дирихле дискретного $\mathrm{SU}(2)$-лапласиана спиновых сетей с УФ-обрезкой через зазор площади.
27. **`WaldKSSViscosityBridge.lean`** (Dir. 64–67) — сохранение голографической границы вязкости Ковтуна — Сона — Старинца $\eta_{\text{eff}}/s \ge \hbar/(4\pi k_B)$ во всех режимах завихрённости.
28. **`SymPyGeneratedWitnessBridge.lean`** (Dir. 81–86) — сквозная верификация символьных антивакуумных свидетелей ОДУ из Python/SymPy в Lean 4.
29. **`ConformalFalsifiabilityThresholdsBridge.lean`** (Bridge #28) — порог накопления событий для телескопа Эйнштейна ($N > B_{\text{thresh}} / \Delta\ln B$, $N \ge 72$), усиление амплитуды эхо для BNS против BBH и разделение масштабов в 3D DNS.
30. **`ConformalUpperBoundAndSuperfluidBridge.lean`** (Bridge #29) — явная верхняя граница $\kappa \le \varepsilon_{\text{det}} / c_{\text{sens}}$ из нулевых данных GWOSC, квадратичное усиление $(\xi_{\text{coh}}/l_P)^2$ в сверхтекучем $^4\text{He}$/БЭК и строгая диссипация в галёркинских ОДУ без контрактов на гладкость PDE.
31. **`ConformalLogToQuadraticBridge.lean`** (Bridge #30) — точный множитель $\ln 2$ при переходе от логарифмического фактора к квадратичному (`log_factor_ge_quadratic_ln2`), согласованная активация в ядре квантового вихря и поправка спина Керра $2/(1 + \sqrt{1 - \chi^2}) \ge 1$.
---

## 5. Новые мосты по результатам VGAE-поиска (3 модуля)
Связывают слабые пределы Галёркина, $O(3)$-коррекцию моментов и устойчивость дальних мод `float64`.

32. **`GalerkinCurlMollifyBridge.lean`** (Bridge #32) — сходимость радиуса сглаживания `mollifierRadiusENNReal` к нулю и вывод слабого предела УЧП (`galerkin_limit_from_curl_mollifier_bound`).
33. **`PlanckVorticityMomentRepairBridge.lean`** (Bridge #33) — $O(3)$-эквивариантность матричной коррекции моментов $B^{-1} d$ и сохранение планковской кривизны Риччи $R(\|\omega\|) = 2\|\omega\|^2/c^2$.
34. **`Float64TorusFarModeBridge.lean`** (Bridge #34) — объединение сертификации шага IEEE-754 `float64` с дробным показателем оператора на торе и оценкой дальних мод (`float64_cfl_preserves_torus_and_farmode_bounds`).