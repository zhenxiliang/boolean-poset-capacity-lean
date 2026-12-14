# 第十版形式化覆盖说明

**GPT、甄喜亮、胡涵**　·　2026 年 12 月 13 日

## 已由 Lean 核验的数学结论

| 手稿 | 主要结论 | 主要入口 |
|---|---|---|
| [容量主稿](capacity.md) | 前缀规划最优解、最短最优长度、分块不变性、任意大小骨架和分量的上界、最坏误差两侧界、整数误差与首项常数 | [TenMain](lean/TenMain.lean)、[TenCor](lean/TenCor.lean)、[TenC](lean/TenC.lean)、[TenSharp](lean/TenSharp.lean) |
| [舍入](parallel/rounding.md) | 四轮匹配、浮动取整、起秩与标签分配、按高度改进的 A.1 至 A.3、步长 13 | [ProbMatching](lean/ProbMatching.lean)、[TenAssign](lean/TenAssign.lean)、[ProbHeightRate](lean/ProbHeightRate.lean)、[Prob13](lean/Prob13.lean) |
| [极值构造](parallel/obstructions.md) | 秩带切口、矩形分解、精确主项、重选骨架、两层反链族复制数及线性差距 | [LongMaximum](lean/LongMaximum.lean)、[LongAlternative](lean/LongAlternative.lean)、[TenTwoLP](lean/TenTwoLP.lean)、[TenCopyLimit](lean/TenCopyLimit.lean)、[OrdBoxesGap](lean/OrdBoxesGap.lean) |
| [临界窗口](parallel/critical-chains.md) | 连续分配、有限组链充要判据 (C)、极值函数的两支、临界常数和小骨架极限 | [TenDiscrete](lean/TenDiscrete.lean)、[LongFinal](lean/LongFinal.lean) |
| [秩容量](parallel/alternative.md) | (1) 至 (10)、完全分层序的路径代价、秩与维数的整数值域、动态规划、满载与渐近线性项、审稿 R1 至 R3 | [OrdSpectrum](lean/OrdSpectrum.lean)、[OrdJoint](lean/OrdJoint.lean)、[OrdHeightRange](lean/OrdHeightRange.lean)、[OrdLinear](lean/OrdLinear.lean)、[TenDP](lean/TenDP.lean) |

完整的逐项对照分别见[主稿与离散匹配](MAIN-MAP.md)、[概率与高度](PROB-MAP.md)、[长链与临界窗口](LONG-MAP.md)、[秩容量与补充结论](RANK-MAP.md)。区分 `m`、`b`、`N` 的含义很重要。`m` 是待尝试的后缀维数，`b` 是从容量取整后得到的后缀位数。长链族切口中的 `N` 是删去一位后的维数。高度附录的 $`H`$ 才表示最长链点数，定理 C 用 $`H_0`$ 表示截断的分量点数。

## 必须保留的范围说明

1. **复杂性附录。** [OrdPromise](lean/OrdPromise.lean) 给出 CLIQUE 的参数化构造、规模、饱和、准确高度、两种可能的秩容量和逐向判定等价，也证明秩赋值证书。补充的 [AllGraphs.lean](checks/AllGraphs.lean) 按图规模处理平凡输入，覆盖全部显式有限简单图。[OrdAmplify](lean/OrdAmplify.lean) 证明全局两端偏序的序和放大、固定后缀的归约及证书。[OrdSearch](lean/OrdSearch.lean) 与 [TenDP](lean/TenDP.lean) 证明压缩计算、状态数与试探次数界。没有在具体机器模型内形式化 NP 的定义、两项外部源问题的 NP 困难性或全部编码和运行时间。因此附录 B 的两句“NP 完全”仍要结合[原文列出的文献](parallel/alternative.md)及算法复杂性论证理解。不能把它们称为 Lean 中无前提的 NP 完全性定理。
2. **证明路线。** 尽量保持同一数学命题。在个别位置采用更直接的证明，例如四分网格与 Hall、离散零一矩阵、无条件二阶矩、等分布的移动平均法。原稿辅助步骤中的每个条件方差式、插值式和粗数值界没有逐行照录。关键结论通过独立的实际实例与量词复述进行检查。
3. **最优性。** 普适中间区间的最优首项系数、$`r=0,1`$ 的部分匹配下界、$`h=2,3`$ 的一般下界及任意联合增长时的高度精细依赖仍属原稿留出的问题。现有形式化没有扩大原稿的解决范围。
4. **审查含义。** Lean 保证编入的命题在所列逻辑依赖下成立。数学命题与文字的一致性还需要审查定义。本文的独立复核由新的智能体完成，不构成人类同行评审，也没有验证首发性。

## 复验和补充算例

冻结文件清单为 [CODE.sha256](CODE.sha256)，包含 `lean/` 下 200 个 Lean 文件和 3 个环境文件。主项目共 199 个数学模块、1 个依赖检查模块。独立审查文件与三份补充检查位于主项目之外，没有作为任何项目证明的前提。

- [ExactTable.lean](checks/ExactTable.lean) 用内核计算核对秩容量稿式 (6) 后整张表。对 $`m=100`$ 得 $`D_m=6935`$。[SharpLog.lean](checks/SharpLog.lean) 证明对数和的精确恒等式及带明确常数的对数误差。
- [长链构造程序](checks/long_chains.py) 实际生成小型标签并查重，另核对 18,528 组中央带、9,312 组截断和、512 组短段及 3,976 组大分量参数。[输出](records/long_chains.log)中的 `copies` 是构造数，`best_band_bound` 是最强切口上界，两者可能不同。
- [秩程序](checks/rank.py) 用上集覆盖法独立求 $`d`$，用极小点调度法求 $`\rho`$，逐一核对 0 至 7 点共 101,660 个带拓扑编号的传递关系，含空序和同构的不同编号。[输出](records/rank.log)前八行记录点数、关系数、各 $`\rho`$ 对应的维数列表。附录 C 的程序与执行记录单独重放，未把 Python 解释器或有限枚举作为一般数学证明的公理。

[编译及审查结论](REVIEW.md)　·　[运行方法](README.md)　·　[逐项公理输出](records/axioms.log)

