# 分组匹配、二项预算和高度附录的 Lean 证明索引

[舍入稿](parallel/rounding.md)、[容量主稿第 3.2 节](capacity.md)及[审稿第 7 节](reviews/route.md)在这里共用 [BlocksLP](lean/BlocksLP.lean) 的 `Decomposition`、`Feasible` 和 `Lambda`，以及 [Dimension](lean/Dimension.lean) 的 `BooleanExtensions.dim`。外部点集在 Lean 中记作 `A`。给定分解后，外部的任意非空链都落在同一分量中，故高度上界写成 `¬OrdRanks.HasChain A (H+1)`。后缀长度固定记作 $`m`$。

导入 [ProbHeightRate](lean/ProbHeightRate.lean) 和 [Prob13](lean/Prob13.lean) 可以读到本索引中全部 43 个 `Prob` 模块。下列定理在有限类型上证明，允许任意大的有限图、分量族和测试族。

## 舍入稿第 2 节

| 结论 | Lean 声明及证明 |
|---|---|
| 独立性与局部引理 | [ProbBase](lean/ProbBase.lean) 用实数权重定义有限乘积概率。交换两份样本在选定坐标集上的取值，得到 `TestRounding.independent`。[ProbLocal](lean/ProbLocal.lean) 的 `localLemma` 通过归纳直接比较避开事件的概率，给出 $`ep(\Delta+1)\le1`$ 下的正支撑见证。 |
| 集中式 (3) | [ProbTail](lean/ProbTail.lean) 的 `mgf`、`concentration`、`simultaneous` 对非负有界和证明双侧尾界 $`2\exp(-\epsilon^2 U/(8B))`$ 及稀疏依赖下的同时控制。指数二阶余项直接用于单个取值，再用 $`X^2\le BX`$。 |
| 变量和事件计数 | [ProbScale](lean/ProbScale.lean)、[ProbSample](lean/ProbSample.lean)、[ProbGraph](lean/ProbGraph.lean) 从单项下界和期望上界证明每个测试至多涉及 $`2^{2m}`$ 条边。设 $`n=2^{2m}`$，直接用 $`n^2(n+2)K`$ 作为依赖度上界。 |
| 前三轮 | [ProbThin](lean/ProbThin.lean) 的 `roundOne` 独立稀疏化。[ProbSplit](lean/ProbSplit.lean) 的 `splitSide` 适用于任一侧随机分组。[ProbGroups](lean/ProbGroups.lean) 的 `grouped` 同时得到新左度下界、右度上界和每组测试总权上界。 |
| 第四轮 | [ProbBirkhoff](lean/ProbBirkhoff.lean) 的 `positiveInjection`、`matchingLaw` 用 Hall 定理和减去最小正匹配权的归纳证明矩形分数匹配分解。方阵取左右点集的不交并为指标，补入原矩阵的转置和列亏损对角阵。[ProbLast](lean/ProbLast.lean) 为每一对块与组独立抽取全局匹配，只读取对应部分。正支撑保证不同部分不会冲突。 |
| 匹配结论 (2) | [ProbMatching](lean/ProbMatching.lean) 的 `TestRounding.matching` 对 $`m\ge8`$ 给出左侧到右侧的单射、正边支撑和所有测试的 $`7/m^2`$ 增量。零权边的测试系数自动屏蔽。该门槛只用于概率引理。 |

主稿实际的起秩选择、条件期望更新、逐秩归纳和接回骨架见 [TenAssign](lean/TenAssign.lean) 的 `Route.packing` 及其依赖。独立地取每个分量的随机变量时，所用局部引理没有对全部前缀或全部测试作并集估计。

## 从二项预算到位数余量

- [ProbEstimateBand](lean/ProbEstimateBand.lean) 的 `Route.volume_split` 用起秩的显式双射证明中间带恒等式。中央带之外的两尾由 [LongBand](lean/LongBand.lean) 的指数界控制，得到 $`4/m`$。再扣掉主稿的 $`12/m`$，`rel_allowance` 给出相对损失至多 $`30(h-1)W_m/2^m+16/m`$。
- [ProbEstimateWide](lean/ProbEstimateWide.lean) 的 `reverse_ratio` 从相邻二项式系数的比值推导中层附近的下界。`wide_allowance` 对 $`100h\ge\sqrt m`$ 在中心左边取 $`\lfloor\sqrt m\rfloor`$ 项。其余情况用 [ProbEstimate](lean/ProbEstimate.lean) 的 `narrow_allowance`。`Route.log_allowance` 在 $`m\ge2^{30}`$、$`1\le h`$、$`120h\le m`$ 时证明位数余量上界 $`2^{45}\Psi(m,h)`$。

## 附录 A.1 和 A.2

[ProbHeightWindow](lean/ProbHeightWindow.lean) 的 `share_mass`、`share_average` 和 `share_order` 给出排列区间候选总量、均匀期望和比较关系。[ProbHeightAssign](lean/ProbHeightAssign.lean) 允许同一分量内多点共用一个高度。[ProbHeightLoad](lean/ProbHeightLoad.lean) 同时控制每个完整标签的总负荷。[ProbHeight](lean/ProbHeight.lean) 的 `HeightRounding.appendix_one` 在 $`m\ge8`$、$`t=\lceil\log_2(100hm^3)\rceil\le\lceil m/4\rceil`$ 且 $`2t(H-1)\le m-2\lceil m/4\rceil`$ 下证明 (A1)。[ProbHeightRate](lean/ProbHeightRate.lean) 的 `appendix_one_rate` 给出 $`m\ge2^{30}`$ 时的明确充分余量 $`128H\log_2(hm)/\sqrt m`$。

[ProbHeightUniform](lean/ProbHeightUniform.lean) 的 `HeightRounding.appendix_two` 对 $`m\ge2^{33}`$、$`1\le H\le h`$ 证明 (A2)，绝对常数取 $`10000`$。[ProbHeightRate](lean/ProbHeightRate.lean) 的 `combined` 将其中的 $`H\log_2(2h)`$ 改为 $`\min\{h,H\log_2(2h)\}`$。形式证明的几处安排如下。

1. [ProbHeightLarge](lean/ProbHeightLarge.lean) 先按稿件对 $`m\le h^6`$ 证明常数 $`256`$ 的版本。统一证明取 $`t=400\lceil\log_2(2h)\rceil`$，在 $`m\le(2h)^{48}`$ 时直接应用余额足够的排列区间构造。
2. 其余情形取两个 $`n=\lfloor m/3\rfloor`$ 维对称链分解，第一部分占 $`m-2n`$ 位。[ProbHeightAxes](lean/ProbHeightAxes.lean) 每条链只裁去一次 $`3H`$，再把可用锚点轴切成长度在 $`[u,2u]`$ 的片段，其中 $`u=2^d\cdot128h^2`$ 且 $`u^3\le n<8u^3`$。[ProbHeightCapacity](lean/ProbHeightCapacity.lean) 的 `length_bound` 给出单轴损失至多 $`(3H+64)W_n`$。[ProbHeightScale](lean/ProbHeightScale.lean) 证明深度存在及面积预算。
3. [ProbHeightBox](lean/ProbHeightBox.lean)、[ProbHeightBalance](lean/ProbHeightBalance.lean) 和 [ProbHeightTree](lean/ProbHeightTree.lean) 采用两轴同步四分。对子矩形数量的双侧误差由质量守恒和浮动取整得出。[ProbHeightLocal](lean/ProbHeightLocal.lean) 的 `terminal` 在小矩形内同时控制所有坐标。递归结论 `HeightRounding.Box.distribute` 直接对集合指示函数与边界计数证明误差界，免去逐边构造流。
4. [ProbHeightCoarse](lean/ProbHeightCoarse.lean) 保留高度坐标进行初始矩形分配。[ProbHeightChart](lean/ProbHeightChart.lean) 对平移后的各高度叠加边界估计，允许两条轴各移动至多一步。高度差带来的三步位移保证顺序。[ProbHeightHall](lean/ProbHeightHall.lean) 的 `Charts.pack` 对完整标签的候选并集直接用 Hall 定理，取到单射后接回骨架。

## 附录 A.3

[ProbHeightWide](lean/ProbHeightWide.lean) 保留原长链例的点集和骨架比较，在每段连续的 $`w`$ 个点内删除严格比较，计算出 $`\Lambda=2twM+4`$。[ProbHeightGap](lean/ProbHeightGap.lean) 以连续各层的标签并作为区间上端，证明完整内部层各消耗至少 $`\lceil\log_2 w\rceil`$ 个坐标。[ProbHeightCut](lean/ProbHeightCut.lean) 的 `WideLayers.obstruction` 得到稿中含 $`-2`$ 的最大值界及取整后的不可嵌入性。

[ProbHeightExample](lean/ProbHeightExample.lean) 的 `example_at` 汇总四点骨架、分解、精确高度、容量和反例。令 $`g=(t-1)\lceil\log_2 w\rceil`$。允许 $`t,w`$ 随 $`N`$ 同时变化，[ProbHeightLimit](lean/ProbHeightLimit.lean) 的 `asymptotic` 与 `WideLayers.appendix_three` 在 $`g/\sqrt N\to0`$ 时给出

```math
\left(1-\frac{\Lambda}{2^{N+1}}\right)\frac{\sqrt{N+1}}g\longrightarrow\sqrt{2/\pi}.
```

[ProbHeightRate](lean/ProbHeightRate.lean) 的 `WideLayers.polynomial_regime` 还给出沿该族 $`H\le h^{1-\eta}`$、固定 $`\eta>0`$ 时的显式同阶下界。没有主张解决任意变化的 $`H,h`$ 间尚存的缺口。

## 可选的步长 13

[Prob13Scale](lean/Prob13Scale.lean) 用 $`m^{1/20}`$ 的整数幂核验 $`\epsilon=m^{-8/5}`$、$`d=\lceil m^{17/4}\rceil`$、$`K=d^2`$ 和 $`D=d^3`$。充分大条件 `Step13.Big` 取 $`m\ge2^{30}`$ 且 $`m^{1/20}\ge2^{20}`$，`big_eventually` 证明该条件最终成立。[Prob13Matching](lean/Prob13Matching.lean) 用相同的四轮引理，[Prob13Layer](lean/Prob13Layer.lean)、[Prob13Sweep](lean/Prob13Sweep.lean) 和 [Prob13Route](lean/Prob13Route.lean) 用新参数完成逐秩选取。

[Prob13](lean/Prob13.lean) 的 `Step13.optimized` 证明起秩跨度 $`13(h-1)`$ 和系数 $`1-12m^{-3/5}`$ 的充分条件。`relative` 与 `remainder_limit` 给出相对损失的上界 $`13(h-1)W_m/2^m+4/m+12m^{-3/5}`$，以及余项乘 $`\sqrt m`$ 后趋于零。这里采用独立的大维数门槛，没有断言常数 13 最优。

## 核验范围

此索引覆盖舍入稿的概率引理、附录 A、主稿二项预算估计及审稿的常数改进。主稿与其他分稿的其余结论另有模块。上述分组、链分解和局部引理给出数学存在性证明，没有核算随机实现的运行时间。证明采用的另一条路线保留了各结论，未逐条重现原文 A.2 的边流数值中间式或外尾的切比雪夫推导。
