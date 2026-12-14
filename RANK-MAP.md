# 秩容量稿的 Lean 证明索引

[秩容量稿](parallel/alternative.md)和[独立审稿](reviews/rank.md)使用的维数就是 [Dimension.lean](lean/Dimension.lean) 的 `BooleanExtensions.dim`。它在真正的有限偏序上对保序单射取最小位数。下表未标命名空间的声明均在 `OrdRanks` 下。表中结论按任意输入或任意满足文中条件的参数证明。

## 秩容量与完全分层序

| 手稿 | Lean 声明及证明内容 |
|---|---|
| (1) | [OrdRank](lean/OrdRank.lean) 的 `FitsRanks`、`Feasible`、`rho` 分别定义一个秩表的约束、可行性和最小位数。`feasible_iff` 给出向满秩层序的弱嵌入等价条件。`rho_iff`、`volume`、`rho_le_dim`、`dim_lt_size`、`chain_rho` 证明单调、体积和高度界。 |
| (2) 与引理 2 | [OrdPath](lean/OrdPath.lean) 的 `dim_K` 给出任意正层列的精确维数，包含空列。下界用截至当前层的全部标签并作为坐标分界，按分界是否已被使用给边定向。 |
| (3) 和空秩 | [OrdFill](lean/OrdFill.lean) 的 `fill` 对任意正容量表成立。它取占用秩数最多的严格赋秩，将空位逐格向重秩移动。`dim_le_G` 只需要可行性与点数下界。`rank_bounds` 汇总非空偏序的界。 |
| (4) | [OrdValues](lean/OrdValues.lean) 的 `G_spec`、`D_step`、`intermediate` 证明最优层列存在、单点增量界和中间值。[OrdSpectrum](lean/OrdSpectrum.lean) 的 `Pad.extend` 将孤点放入未用标签。`spectrum` 同时证明整数值域、非空参数范围、指定高度实现。`sharp_error` 和 `minimax_error` 给出最优单侧及双侧误差。 |
| 第 4 节判定 | [OrdSchedule](lean/OrdSchedule.lean) 的 `eager_rho` 证明只需考虑每步尽量取满极小点的排程，`pairs_bound` 证明互不相交的两集合至多有 $`3^N`$ 对。 |
| (5) | [OrdDP](lean/OrdDP.lean) 的 `run_optimal`、`D_run` 把两状态递推与路径定向最小值相连。[OrdTable](lean/OrdTable.lean) 的 `step_formula`、`run_ok` 和四条 `step_` 转移引理证明费用差至多一及四行转移表。 |
| 压缩候选 | [OrdCompress](lean/OrdCompress.lean) 的 `compress_profile` 保留两个终态费用并使点数不增。`compressed_G` 证明使用压缩候选并允许少于 $`N`$ 点，最优值仍等于 $`G(N,m)`$。`state_bound` 证明费用界。[OrdSearch](lean/OrdSearch.lean) 的 `candidate_mem`、`candidates_bound`、`run_mem`、`state_count`、`trials_bound`、`rows_bound` 给出至多 $`3m+1`$ 个候选、每轮 $`2((m+1)^2+1)`$ 个状态格、总共至多 $`12(m+1)^4`$ 个候选转移以及两行至多 $`8(m+1)^2`$ 个状态格。 |
| (6) | [OrdFull](lean/OrdFull.lean) 的 `full_formula`、`power_iff` 证明精确修正项。用二进赋值排除内秩为 2 的幂，用模 8 的余数处理 $`m+1`$ 是2 的幂的情形。[OrdValues](lean/OrdValues.lean) 的 `G_full` 与 [OrdCorollaries](lean/OrdCorollaries.lean) 的 `full_maximum` 证明满容量取最大值。 |
| (7) | [OrdLogs](lean/OrdLogs.lean) 的 `row_next`、`row_limit` 用相邻行的对数和之差、Stirling 公式及 Cesàro 平均求线性项。[OrdGrowth](lean/OrdGrowth.lean) 的 `dimension_split` 分离取整代价，`growth` 证明余项为 $`O(m)`$。 |
| (8) | [OrdSuffix](lean/OrdSuffix.lean) 的 `pre` 以乘积目标定义后缀松弛。`pre_zero`、`suffix_bounds`、`pre_step` 分别证明零前缀等价条件、三条维数界和并入一位后的下降。 |
| (8a)、R1 | [OrdPrefix](lean/OrdPrefix.lean) 的 `optimal_count`、`suffix_upper` 控制后缀像及维数。[OrdHead](lean/OrdHead.lean) 的 `head_dim` 证明加前置链的精确代价。[OrdJoint](lean/OrdJoint.lean) 的 `joint_spectrum`、`joint_error` 给出两类输入的完整联合值域与最优误差。 |
| (9)、(10) | [OrdHeight](lean/OrdHeight.lean) 的 `charge`、`height_upper` 给出单步不等式和任意有限偏序上界。[OrdBuild](lean/OrdBuild.lean) 分别构造大小两区间的极值列。[OrdHeightRange](lean/OrdHeightRange.lean) 的 `height_spectrum`、`height_maximum` 给出全部取值和极值实现。$`N>h`$ 时使用等价非负整数式 $`(k-1)h+\lfloor(N-h)/2^{k-1}\rfloor`$。 |
| 边界 | [OrdBoundary](lean/OrdBoundary.lean) 的 `zero_dim`、`cube_exact`、`forced_cube`、`forced_full`、`small_suffix`、`full_three`、`suffix_mono`、`zero_suffix_range` 包含空序、满秩强制性、小后缀、前缀单调性和 R1 的零前缀补充。 |

## 平均取整与线性项

[OrdLinear](lean/OrdLinear.lean) 的 `Average.equidistribution` 证明对每个 $`0\le b\le1`$，第 $`m`$ 行全部 $`m+1`$ 个二项式系数的二进对数小数部分落入 $`[0,b)`$ 的比例趋于 $`b`$。`mean_round` 证明取整代价之和除以 $`m`$ 趋于 $`1/2`$。`linear_term` 证明 (A.1) 的小 $`o(m)`$ 余项。

形式证明使用另一条直接的均匀分布证明。设 $`g(x)=\lceil x\rceil-x`$。[OrdPotential](lean/OrdPotential.lean) 用 $`g(x)(g(x)-1)`$ 的二次多项式上界，控制短区间上 $`1-2g(x)`$ 的总和。[OrdDelta](lean/OrdDelta.lean) 证明从 $`\lfloor mx\rfloor`$ 起长为 $`\lfloor\sqrt m\rfloor`$ 的区间内，固定步长的相位差一致接近局部斜率乘步长。[OrdLocalMean](lean/OrdLocalMean.lean) 排除可数个斜率为有理数的点，用狄利克雷逼近选步长。[OrdGlobalMean](lean/OrdGlobalMean.lean) 通过支配收敛和首尾误差将局部平均转回整行平均。对正负两种相位和任意平移都成立，从两个平移的差直接得到区间计数。这个证明无需把纸稿的复指数求和和三角多项式逼近当作前提。

## 审稿补充与归约

- **R2**　[OrdSpan](lean/OrdSpan.lean) 的 `Ends.formula` 在任意有限偏序上使用两个非空端层反链作为子集，证明删去多点端层后的精确跨度公式，允许中间为空。[OrdTrim](lean/OrdTrim.lean) 的 `span_K`、`span_antichain` 明确给出删层列传入 $`D`$ 的公式及单层边界。[OrdSmallSpan](lean/OrdSmallSpan.lean) 的 `span_two`、`span_three` 给出两层和三层简式。[OrdCorollaries](lean/OrdCorollaries.lean) 的 `rank_span_spectrum` 和 `joint_span_witness` 证明带高度条件的跨度值域与同时实现 $`e=d`$。
- **R3**　[OrdGreedy](lean/OrdGreedy.lean) 的 `deficit` 对任意正容量表给出失败时的未满秩证书。[OrdCentral](lean/OrdCentral.lean) 的 `largest_spec` 和 `rank_height_necessary` 证明连续中央秩取到最大容量和及必要性。[OrdSlots](lean/OrdSlots.lean) 与 [OrdSharpRank](lean/OrdSharpRank.lean) 给出极值构造及 `rank_height_spectrum`。参数为 $`h=s+1\ge2`$、$`m=t+1`$。高度一由 `height_one` 处理。[OrdCriticalSpan](lean/OrdCriticalSpan.lean) 的 `isolate_span` 证明任意补孤点不改跨度，`small_span_rank` 对 $`h\ge3`$ 进一步得到相同取值范围内可同时实现 $`e=h-1`$。
- **附录 B 定理 4 的归约**　[OrdClique](lean/OrdClique.lean)、[OrdCliqueProof](lean/OrdCliqueProof.lean) 和 [OrdPromise](lean/OrdPromise.lean) 中的 `Clique.Instance.Point.reduction` 以边为互异二元顶点集的简单图为输入，参数满足 $`2\le k\le v`$ 和 $`\binom k2\le w`$。输出是实际有限偏序，包含满链和三个时隙。把允许时间区间严格分开的点直接排成先后，另给每个顶点和关联边加比较。这一构造比正文列出的生成关系多写了若干必然先后关系。证明点数为 $`2^m\le64(v+w+2)^2`$、高度 $`m+1`$、两种答案的秩容量分别为 $`m,m+1`$。`rank_certificate` 和 `certificate_tests` 给出证书条件及两项扫描数界。
- **附录 B 推论 5 的归约**　[OrdAmplify](lean/OrdAmplify.lean) 的 `copies_spec`、`amplification` 对有全局两端的偏序作显式序和放大，证明线性点数和判定等价。`prefix_certificate` 给出固定后缀的证书条件。
- **范围边界**　这些归约与证书定理给出了数学构造、正确性和所列规模界。[AllGraphs](checks/AllGraphs.lean) 还补证全体显式简单图的输入归一化。未在计算机模型内定义 NP、证明外部源问题的 NP 完全性或核算位复杂度。第 4 节的压缩搜索证明候选限制和状态范围，[TenDP](lean/TenDP.lean) 另证逐层保留同状态最小点数的正确性，未对机器实现逐步计时。附录 C 的指定 Python 实现、实跑表和文献归属不属于 Lean 定理。若干说明性小例子由一般公式覆盖，未逐项单列。

## 其他两篇分稿中的接口

- [极值构造第 5 节](parallel/obstructions.md) 的单份维数由 [OrdBoxes](lean/OrdBoxes.lean) 的 `BoxesGap.single_dim` 证明。`component_bound` 针对任意连通诱导子序，`rank_cones` 同时给出秩容量和两锥条件。[OrdBoxesRate](lean/OrdBoxesRate.lean) 与 [OrdBoxesGap](lean/OrdBoxesGap.lean) 的 `BoxesGap.linear_gap` 在同一批实例上令真实维数大于 $`2l`$，所有单独检验在更短维数 $`2\lfloor cl\rfloor`$ 通过，其中 $`\alpha+\tau<c<1`$。小骨架前缀容量直接调用 `Boxes.every_skeleton`，复制数阈值调用 `Boxes.copy_limit`。
- [临界窗口第 1.3 节](parallel/critical-chains.md) 的有限拼接由 [OrdStitchHall](lean/OrdStitchHall.lean)、[OrdStitchRoute](lean/OrdStitchRoute.lean) 和 [OrdStitch](lean/OrdStitch.lean) 完成。`Slots.Defect.matching` 添加向下取整的亏损数个虚拟目标，`Slots.stitch_route` 递推限制下一步可用起点，`Slots.stitch` 从 `Slots.Ready` 与各组数量界推出 `LongChains.Critical.Packed`。此步的输入来自独立的染色与亏损估计。
