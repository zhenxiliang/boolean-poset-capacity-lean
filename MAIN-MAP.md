# 主稿与离散匹配的 Lean 索引

本文的符号顺序与[容量主稿](capacity.md)一致。所有相对路径均在本包内。Lean 的 `Cube n` 是 `Finset (Fin n)`。偏序嵌入是保序单射，允许不可比点的像可比。

## 1　原始定义和参数

| 主稿 | 可复核的 Lean 声明 |
|---|---|
| 最小位数 | [BooleanExtensions](lean/BooleanExtensions.lean) 的 `Weak` 同时要求单射和非严格包含。[Dimension](lean/Dimension.lean) 中的 `Admits` 量化所有映射，`dim` 取最小可行自然数。 |
| 式 (1) | [BlocksLP](lean/BlocksLP.lean) 的 `A` 是外部点集，`idx : A → I` 给出分块。`Decomposition` 的三项依次是大小、跨块无比较、骨架不夹在外部点之间。`Feasible` 给每行一份随机保序前缀，另计骨架占用。`costs` 限制前缀长度，`Lambda` 是实际下确界。`attained`、`sandwich` 证明取到和基本界。 |
| 局部标号、分块 | [BlocksDecomposition](lean/BlocksDecomposition.lean) 的 `local_iff` 说明局部标号可以延拓。`enlarge` 修复有跨越点的骨架。[LongInvariant](lean/LongInvariant.lean) 证明可比点同块的两种分块给出同一容量及最短最优位数。[TenOpt](lean/TenOpt.lean) 中 `OptAt` 与 `rStar` 分别定义最优位数的判据和其中最小者。 |
| 单点分量与取整 | [TenNormalize](lean/TenNormalize.lean) 的 `independent_exact`、`dyadic_iff` 证明 $`h=1`$ 精确公式和二进制区间判据。后者把对数天花板译为两侧幂不等式，保留了等于二的幂和零位两种端点。 |

其中 `Blocks.sparse_vec` 复用前期的有限维线性代数证明，本版把该辅助引理改为可从其他模块调用。未引用前期项目的二进制产物。

## 2　从分数前缀到实际嵌入

1. [TenFloat](lean/TenFloat.lean) 的 `active_sparse` 同时固定行和与活跃坐标。`low_charge` 界定任一剩余支撑可能造成的负荷增加总和。`float_on` 对活跃坐标集归纳，删除一个增加量不超过 $`h`$ 的约束，再以支撑嵌套补回该坐标的误差。`float` 的结论与前缀数无关。
2. [TenBudget](lean/TenBudget.lean) 的 `edge` 为 $`\lceil m/4\rceil`$，`span` 为 $`30(h-1)`$，`volume` 是式 (3) 中的二项式和，`allowance` 已乘 $`1-12/m`$。[TenStarts](lean/TenStarts.lean) 证明起秩概率总和、逐点边际和单层余量。[TenAssign](lean/TenAssign.lean) 的 `mean`、`assign` 同时选择整块前缀和起秩。使用 [TenColor](lean/TenColor.lean) 的 `local_numbering` 对同块点按线性扩张编号。
3. [TenJump](lean/TenJump.lean) 的 `step` 在包含指定集合的所有目标秩标签间均分。`bridge` 由区间计数和组合恒等式证明两次转移的全期望公式。`huge_choose` 在 $`m\ge2^{30}`$ 时给出 $`m^{24}`$ 的分母下界。
4. [TenLayer](lean/TenLayer.lean) 的 `Plan` 允许每块每秩至多一个点。`c_size`、`c_total`、`source_size`、`target_size` 检查跨块测试及两侧规模。[TenRoute](lean/TenRoute.lean) 的 `Plan.pick` 真正调用 [ProbMatching](lean/ProbMatching.lean) 的 `matching`。[TenSweep](lean/TenSweep.lean) 的 `update_load`、`sweep` 用有限步归纳维持负荷、包含、目标秩和单射。整条概率论证另见[概率证明索引](PROB-MAP.md)。
5. [TenAssign](lean/TenAssign.lean) 的 `Route.packing` 由最终合法日程给出后缀，调用 [BlocksPack](lean/BlocksPack.lean) 的 `glue` 接回骨架。结论是 `Admits P (r+m)`，证明前提不含任何待补的匹配、取整或嵌入假设。

## 3　A、B、C 和两个精确区间

| 结论 | 文件及参数 |
|---|---|
| A，式 (2) | [TenMain](lean/TenMain.lean) 的 `Route.theorem_A` 适用非空有限偏序、任意合法前缀方案和 $`m,h\ge1`$。用 $`C=2^{45}`$。`automatic` 处理小 $`m`$ 及大 $`h`$ 的空前件，`log_allowance` 处理其余情形。 |
| A.1，式 (4) | [TenCor](lean/TenCor.lean) 的 `corollary_A1` 用 $`C'=2^{47}`$。`correct_scale` 和 `corollary` 允许任意最优前缀长度，再实例化为最短者。 |
| B，式 (5) | [LongGap](lean/LongGap.lean) 量化失败的实际偏序实例。`Route.theorem_B` 取 $`r\ge2,m\ge256,h\ge4`$。位数误差夹在 $`\Psi/2^{21}`$ 与 $`2^{45}\Psi`$ 之间。相对余量夹在 $`\min(1,h/\sqrt m)/4096`$ 与 $`2^{46}\min(1,h/\sqrt m)`$ 之间。`sharp_upper` 单独给出小分量界。下界和 `delta_eq` 见[长链索引](LONG-MAP.md)。 |
| C，式 (9) | [TenLoss](lean/TenLoss.lean) 的 `Losses full r b h` 量化真实实例，`full=true` 固定容量严格等于 $`2^{r+b}`$，另一类固定向上取整。`worst` 为自然数上确界。[TenC](lean/TenC.lean) 的 `theorem_C` 同时证明最大值属于该集合及两侧界，常数为 $`1/1048577`$ 和 $`2^{48}`$。 |
| 小分量 | `exact_one` 在 $`r\ge2,b\ge16,h\ge4,(2^{47}h)^2\le b`$ 时证明最坏恰多一位。`one_more` 的上界允许任意非负前缀长度。阈值是充分条件。 |
| 大分量 | [TenSharp](lean/TenSharp.lean) 的 `LargeBlock.leading_one` 允许 $`r=0,1`$。令 $`H=\min(h,2^{r+b})`$。对任意正整数 $`q`$，若 $`b\ge2,H\ge1024q^2,H\ge4qb`$，则相对误差 $`\vert \mathrm{worst}/H-1\vert \le 1/q`$。 |

[TenColor](lean/TenColor.lean) 的 `dim_colour` 先按前缀浮动取整，再对外块共享前缀的冲突图贪心着色。`dim_colour_simple` 给出整数对数形式。[TenSlack](lean/TenSlack.lean) 的 `slack_plan` 为每个外块取常值随机前缀，按各列剩余槽数选取。它在 [TenLarge](lean/TenLarge.lean) 中应用到真实构造。`exact_opt` 证明容量与最短前缀，`real_obstruction` 证明真实维数下界。形式化取 $`R=\min(r,\lceil\log_2H\rceil)`$，$`K=\min(H,2^{b+R}-R-1)`$，与正文选择最小可用 $`R`$ 的写法略有区别。有限式 `two_sided` 给出明确整数上下界，足以证明首项系数。

## 4　高度二反例和临界窗的离散步骤

- [TenMix](lean/TenMix.lean) 的 `mixture_bound` 把任意有限概率空间上的全局随机标号转回原前缀线性规划。取区分骨架的少量位时，按每个投影前缀对应的原列总数控制费用。
- [TenBoxes](lean/TenBoxes.lean) 先留最大的子立方体。[TenLocal](lean/TenLocal.lean) 用一个附加位把共同尾串限制在非空非满的位置，以辅助单射计数每个标签的期望占用。[TenTwo](lean/TenTwo.lean) 构造实际高度二偏序。[TenTwoLP](lean/TenTwoLP.lean) 的 `every_skeleton` 对 $`16|S|\le M`$ 的任意骨架证明 $`\Lambda=2bM`$。
- [TenDouble](lean/TenDouble.lean) 双计中心和已用位置，归纳选取不重标签。[TenCopies](lean/TenCopies.lean) 给出 `lower_copies` 与 `upper_copies`。[TenEntropy](lean/TenEntropy.lean) 直接用二项分布的众数证明含 $`\ln(n+1)`$ 余项的熵估计。[TenRate](lean/TenRate.lean)、[TenExponent](lean/TenExponent.lean) 和 [TenCopyLimit](lean/TenCopyLimit.lean) 证明参数存在唯一及 `copy_limit`。单份维数与线性差距见[秩容量索引](RANK-MAP.md)。
- [TenGale](lean/TenGale.lean) 把零一矩阵的每个候选位置拆为一对辅助点，用 Hall 定理满足行需求及列上界。[TenStrips](lean/TenStrips.lean) 在取极限前固定颜色数。每一实际秩作为一列，[TenTracks](lean/TenTracks.lean) 把被选的秩重新排序。这一证明直接从严格割条件构造路线。
- [TenMoment](lean/TenMoment.lean)、[TenError](lean/TenError.lean) 证明不相交坐标上的独立性及无条件二阶矩界。相邻秩使用共同邻点至多一个，避免把共享坐标误当作独立事件。[TenDefect](lean/TenDefect.lean) 将行列偏差转为 Hall 亏损。[TenDegrees](lean/TenDegrees.lean)、[TenPaint](lean/TenPaint.lean)、[TenDrift](lean/TenDrift.lean) 验证层间边权、染色和误差。[TenRealize](lean/TenRealize.lean) 选出同时控制全部路线的一次染色。
- [TenDiscrete](lean/TenDiscrete.lean) 使用 [OrdStitch](lean/OrdStitch.lean) 的 `stitch`，证明 `Slots.discrete : DiscreteClaim`。[LongFinal](lean/LongFinal.lean) 直接代入这一证明。终点 `criterion`、`continuous_allocation`、`critical_window`、`critical_capacity`、`critical_skeleton` 均无额外的离散分配前提。

## 5　压缩计算与数值

[TenDP](lean/TenDP.lean) 的 `rows_sound` 和 `rows_dominate` 证明，每次只保留同一状态最少的点数仍保留最优解。`OrdRanks.compute_G` 将可执行的有限集合递推 `compressed` 与按全部层列定义的 $`G(N,m)`$ 相连。有限状态数与候选试探次数见 [OrdSearch](lean/OrdSearch.lean)。这不用于承诺某个解释器的实际机器耗时。

[SharpLog](checks/SharpLog.lean) 另证对数和的精确恒等式与 $`O(\log n)`$ 的显式中间误差。[ExactTable](checks/ExactTable.lean) 由式 (6) 推导表中全部 14 个维数，借助等价的快速递推让 Lean 内核直接核对整数，无需信任外部计算结果。
