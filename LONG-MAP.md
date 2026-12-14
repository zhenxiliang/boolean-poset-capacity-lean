# 长链族与临界窗口的 Lean 证明索引

[LongFinal](lean/LongFinal.lean) 汇合本文涉及的全部模块。主稿和极值构造的声明主要在 `LongChains` 下，通用容量引理在 `Blocks` 下，临界窗口在 `LongChains.Critical` 下。维数使用 [Dimension](lean/Dimension.lean) 的 `BooleanExtensions.dim`，容量使用 [BlocksLP](lean/BlocksLP.lean) 的 `Blocks.Lambda` 和 [TenOpt](lean/TenOpt.lean) 的 `Blocks.rStar`。强制比较只要求标签严格包含，允许不可比点的标签可比。

## 主稿的分块与长链下界

| [主稿](capacity.md) | 形式命题及证明 |
|---|---|
| 第 1 节，分块不变性 | [LongInvariant](lean/LongInvariant.lean) 的 `Feasible.global_law` 将各行独立抽样的标号在共同骨架上拼合，并证明每列期望相等。`Feasible.regroup`、`costs_invariant`、`Lambda_invariant`、`opt_invariant`、`rStar_invariant` 给出两种分块之间的转移和不变性。只需要可比的外部点同块。 |
| 第 2 节，定理 B 的量 | [LongGap](lean/LongGap.lean) 的 `failed` 量化实际非空有限偏序、外部点集和分块。`E`、`Delta` 是并入零之后的实数上确界。`Psi` 采用手稿的截断。[LongIdentity](lean/LongIdentity.lean) 的 `delta_eq` 用闭包证明 $`\Delta=1-2^{-E}`$。 |
| 第 4.1 节，式 (7) | [LongFamily](lean/LongFamily.lean) 的 `Original k M` 有两条独立的骨架链。`P a k M D` 使 $`u`$ 低于其他旧点，另加 $`a`$ 个骨架点和 $`D`$ 个外单点。`components` 证明真实分解。[LongCone](lean/LongCone.lean) 的 `common_split`、`Feasible.cone_lower` 给出删公共位与列负荷下界。[LongEmbedding](lean/LongEmbedding.lean) 的 `length_lower`、`delete_common`、`toFamily` 把真实嵌入接到 [RankCut](lean/RankCut.lean)。[LongPlan](lean/LongPlan.lean)、[LongMix](lean/LongMix.lean) 和 [LongLP](lean/LongLP.lean) 证明 `lambda_exact`、`star_exact`，分别为 $`2^a(2kM+4+D)`$ 和 $`a+2`$。 |
| 第 4.2 节，式 (8) | [LongExamples](lean/LongExamples.lean) 的 `target_example` 取原稿中两个下取整参数，给出分解、最短位数、维数严格下界和容量比上界。[LongBand](lean/LongBand.lean) 的 `tail_bound` 由二项式定理和双曲余弦上界证明两侧指数尾界。[LongMiddle](lean/LongMiddle.lean) 的 `middle_largest`、`middle_average`、`middle_mass` 证明中央区间取最大值、平均层宽单调和较短中央区间的一致下界。 |
| 定理 B 的两个下界 | [LongTailGap](lean/LongTailGap.lean) 控制取整损失和对数。[LongLower](lean/LongLower.lean) 的 `witness_slacks` 用同一实例实现两项下界，`theorem_B_lower` 证明 $`r\ge2,m\ge256,h\ge4`$ 时 $`\Psi\le2097152E`$ 且 $`\min(1,h/\sqrt m)\le4096\Delta`$。[LongSharp](lean/LongSharp.lean) 的 `delta_finite`、`explicit_lower` 给出小分量时的有限界和 $`\sqrt{2/\pi}-\epsilon`$ 形式的显式下界，对所有 $`r\ge2`$ 一致。 |
| 第 5.2 节，容量填满 | [LongExamples](lean/LongExamples.lean) 的 `filled`、`full_capacity`、`full_mem`、`full_base` 给出精确填充、两类成员资格和基准维数不可嵌入。[LongWorst](lean/LongWorst.lean) 的 `full_obstruction` 使用原稿的附加位数 $`s`$。`full_witness` 和 `worst_lower` 对 $`r\ge2,b\ge16,4\le H\le8b,H\le h`$ 证明两类最大附加位数均至少为一，且 $`H^2\le1048576b\,\mathrm{worst}`$。 |

## 极值构造中的长链

[极值构造](parallel/obstructions.md)使用 $`n=N+1`$。$`N`$ 是去掉分隔位后的维数。`maxRows (N+1) k` 对应 $`M_n(k)`$，`standardMax N k` 对应 $`A_n(k)`$。

| 手稿 | 形式命题及证明 |
|---|---|
| 第 1 节，式 (1) 至 (3) | [LongLP](lean/LongLP.lean) 的 `original_lambda`、`original_star` 处理原始两骨架链，允许 $`M=0`$。[LongMaximum](lean/LongMaximum.lean) 的 `max_spec`、`standard_spec`、`exceeds`、`max_shift`、`max_shift_two`、`maximum_bounds` 证明最大值可达、多一份不可嵌入、一般移位切口和两端损失。 |
| 第 2 节，式 (4) | [LongRectangle](lean/LongRectangle.lean) 的 `Rectangle.rectangle` 是所有链位到矩形格点的等价，`mono` 证明沿链两坐标不减，允许指定任意排列。[LongRemainder](lean/LongRemainder.lean) 的 `Rectangle.slot_bound` 用每个完整区段内的模反射实现余数对齐，保留 $`(k-1)^2`$ 的额外损失。 |
| 第 2 节，真实嵌入 | [LongProduct](lean/LongProduct.lean) 的 `width_count`、`area_count` 证明短边总数和矩形面积恒等式。[LongTiling](lean/LongTiling.lean) 构造整格中的链。[LongRows](lean/LongRows.lean) 的 `standard_iff` 证明固定四个标签的原始含义。[LongPacking](lean/LongPacking.lean) 的 `Tiling.survive`、`Tiling.pack`、`Tiling.lower` 删除碰到空集和全集的至多两份，再编码为真实嵌入。 |
| 第 3 节，式 (5) | [LongSharp](lean/LongSharp.lean) 的 `central_estimate` 给出相邻秩差累积的界。[LongError](lean/LongError.lean) 的 `slack_error` 证明 $`2\le k,k^2\le N`$ 时首项误差绝对值至多 $`4k^2/N`$。[LongLimit](lean/LongLimit.lean) 的 `max_asymptotic`、`forbidden_asymptotic`、`standard_asymptotic` 同时覆盖最大数、最大数加一和固定标签最大数，余量乘 $`\sqrt{N+1}/(k-1)`$ 后极限均为 $`\sqrt{2/\pi}`$。 |
| 第 6 节，式 (9) | [LongSkeleton](lean/LongSkeleton.lean) 的 `alternate_skeleton` 对任意给定骨架与分块证明两侧界。通过 [TenMix](lean/TenMix.lean) 的 `mixture_bound` 将全局随机标号投影为实际可行方案。 |
| 第 6 节，式 (10) | [LongBudget](lean/LongBudget.lean) 和 [LongAlternative](lean/LongAlternative.lean) 的 `strongest_spec`、`strongest_limit` 证明最大值存在，并在 $`K=o(M)`$ 下给出小窗口极限。对任意固定的删位数 $`t`$ 先令维数增长，误差至多 $`34/2^t`$，再令 $`t`$ 增大。临界窗口由 [LongFinal](lean/LongFinal.lean) 的 `critical_skeleton` 给出。 |

## 临界窗口

[临界窗口稿](parallel/critical-chains.md)的最终声明都在 [LongFinal](lean/LongFinal.lean)。`critical_window` 同时给出两种极限、极小值表示和两种分支。`critical_capacity` 给出容量损失。`critical_skeleton` 对第一种不可嵌入实例和所有预算内骨架的最大容量证明相同的损失极限。`criterion` 与 `continuous_allocation` 给出式 (C) 和式 (2) 的原始实积分形式。这些最终定理都直接使用 [TenDiscrete](lean/TenDiscrete.lean) 证明的 `Slots.discrete`，调用时无须提供离散匹配假设。

| 手稿 | 形式命题及证明 |
|---|---|
| 局部和累计正态极限 | [LongLocal](lean/LongLocal.lean)、[LongNormal](lean/LongNormal.lean) 的 `log_bounds` 和 `uniform_local` 用相邻二项式系数之比证明有界中央窗口的一致估计。[LongIntegral](lean/LongIntegral.lean) 将中央层逐次增加的秩宽求和，并控制黎曼和两端误差。[LongCLT](lean/LongCLT.lean) 的 `mass_tends`、`tail_tends` 允许任意带宽序列 $`d_N/\sqrt N\to z\ge0`$。 |
| 高斯量和临界点 | [LongGaussian](lean/LongGaussian.lean) 的 `tail_integral`、`R_integral`、`J_integral` 将 $`T,R,J`$ 认同为文中的勒贝格积分，$`J`$ 的参数在非空组上为正。[LongMills](lean/LongMills.lean) 证明导数、两侧 Mills 界和单调性。[LongCritical](lean/LongCritical.lean) 的 `crossing`、`above`、`F_least` 给出两个方程解的唯一性与极值。[LongDecimal](lean/LongDecimal.lean) 的 `critical_decimal` 严格证明 $`0.7515<c_*<0.7525`$。 |
| 式 (1) 的上界 | [LongCriticalUpper](lean/LongCriticalUpper.lean) 的 `shifted_cut` 和 `upper` 将真实极大复制数代入移位切口，使用移动带宽的尾面积极限。 |
| 第 1 节，连续分配与有限化 | [LongAllocation](lean/LongAllocation.lean) 的 `allocation_cuts` 直接从各函数积分、几乎处处范围与负荷约束推出 (C)。正积分保证可积。[LongClipped](lean/LongClipped.lean) 证明裁剪高斯函数的下和逼近。[LongBins](lean/LongBins.lean) 的 `finite_boxes` 把严格割同时化为有限、互不相交的实际秩集合，保留正余量。 |
| 第 1 节，离散装填 | [LongInterface](lean/LongInterface.lean) 给出精确秩箱和互异链的类型。[TenDiscrete](lean/TenDiscrete.lean) 从有限流、独立染色、亏损估计与 [OrdStitch](lean/OrdStitch.lean) 的拼接推出实际链族。[LongCriticalPacking](lean/LongCriticalPacking.lean) 的 `packed_slots` 将这些链变成标准复制数下界。 |
| 第 1.4 节 | [LongCriterion](lean/LongCriterion.lean) 的 `Realized.count` 把真实链族在任意中央区间内的用量限制为每链每秩至多一点，区间外直接用尾容量，得到 `necessary`。[LongAttain](lean/LongAttain.lean) 的 `diagonal_choice`、`sufficient` 通过缩小各组系数和对角选取恢复非严格割。 |
| 第 2 节 | [LongTruncation](lean/LongTruncation.lean) 的 `truncation` 统一处理整个小窗口。[LongTailIntegral](lean/LongTailIntegral.lean) 的 `cutoff_integral` 给出式 (5) 的原始积分不等式。[LongGroups](lean/LongGroups.lean) 的 `single_plan`、`small_plan`、`strict_groups` 给出大窗口单组、小窗口至多两组的确切系数和各子集的割。[LongCriticalLimit](lean/LongCriticalLimit.lean)、[LongCriticalBudget](lean/LongCriticalBudget.lean) 汇合复制数、容量和小骨架极限。 |

### 证明路线与范围

截断不等式的形式证明可省去按 $`0.66`$ 分段的数值论证。设 $`D=T^2+xAT-A^2`$。由 $`D'=A(xA-(1+x^2)T)<0`$ 与 $`D(+\infty)=0`$ 得 $`R^2+xR>1`$。当 $`x\ge c_*`$ 时，$`R(x)\le x`$ 推出 $`2xR(x)>1`$，故 $`R/A`$ 递增。当 $`c\le x\le c_*`$ 时直接用 $`R(x)\ge x`$。于是 $`x+R(x)+cA(x)/A(c)`$ 在 $`x\ge c`$ 递增，代入 $`A(x)=\theta A(c)`$ 即得所需界。

这里按数学结论对照手稿。临界窗的组分配通过 (C) 实现，未单列纸稿每个辅助函数的插值公式、零一向量凸组合、条件方差估计或粗小数的逐项核对。连续分配、有限组充要判据、两分支和容量极限均有闭合的最终定理。极值构造第 4、5 节的高度二家族另由 `Ten*`、`Ord*` 模块处理。本文不对 Python 实验表、复杂性或文献归属作形式化声明。
