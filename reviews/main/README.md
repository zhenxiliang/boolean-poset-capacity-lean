# 主稿、分组匹配和高度附录的独立语义审查

审查对象为[容量主稿](../../capacity.md)、[舍入稿](../../parallel/rounding.md)、[原审稿记录](../route.md)及其在 [Lean 总入口](../../lean/Capacity10.lean) 中实际可用的声明。由未参与对应源码编写的另一智能体执行。项目署名为 GPT、甄喜亮、胡涵。

**结论**　定理 A、推论 A.1、定理 B、定理 C 和两段精确结果均通过本次接口核验。未发现阻断这些结论的前提遗漏、循环论证或量词变化。三个容易误读的地方是局部列与全局映射的关系、自然数减法是否截断和舍入稿第 5 节选定的复制数。下文给出各自的核验办法。

[外部核验文件](Interface.lean) 仅导入 `Capacity10`。本次使用 Lean 4.19.0、项目现有的编译产物和锁定依赖环境，直接检查外部文件，退出码为 0，无告警。文件中的 35 个新定理和 10 个原库声明逐一输出公理依赖，全部只用 `propext`、`Classical.choice`、`Quot.sound`，见[原始输出](compile.log)。本审查负责命题含义和数学连接，完整重新编译和内核重放见[独立构建审查](../fresh/README.md)。外部核验使用被审库的定理，同时对原陈述与库接口之间的差异另作证明。

## 一、定义与退化情形

- `MainAudit.dim_iff` 直接把 $d(P)\le n$ 改写为存在 $P\to\operatorname{Finset}(\operatorname{Fin} n)$ 的保序单射。证明只要求 $x\le y$ 蕴含标签包含，不要求反射偏序。
- `Partition` 用严格三元组和严格比较写出分块条件。`partition_iff` 证明这与 [BlocksLP](../../lean/BlocksLP.lean) 的 `Decomposition` 等价。$A$ 代表外部点集，$S=P\setminus A$。空纤维可以保留，$h$ 约束每个纤维的点数。可比点必须在同一块，组内允许不连通。
- `Menu` 允许任意有限选项集、每行不同的局部标号、重复标号和零权。标号在其他块上的取值完全不受约束。用一个公共选项集没有限制性，各行不同的菜单可用不交并加零权统一。`charge` 把骨架占用计数还原为指示函数。`menu_iff` 利用 [Blocks.local_iff](../../lean/BlocksDecomposition.lean) 逐列延拓，再对延拓到同一全局映射的概率求和，逐列保持期望。反向取正支撑映射的限制。骨架标号 $g$ 只需在骨架上保序且单射。
- `minimum` 对局部菜单的费用及达到最小费用的长度分别给出 `IsLeast`。长度限制为 $r\le (|S|-1)_+$ 的自然数截断，使用 $L$ 的上界不改变最优值。源码的 `Blocks.attained` 处理紧性和达到性，`Blocks.sandwich` 给出 $|P|\le\Lambda\le2^{d(P)}$。[LongInvariant](../../lean/LongInvariant.lean) 用行分布的独立乘积保持全部列期望，分块不变性只要求可比点在同一块。
- `no_skeleton` 得出 $S=\varnothing$ 时 $r_*=0,\ \Lambda=|P|$。`antichain` 把任意粗分块的外反链重分为单点，得到维数精确公式和逐方案的装入条件，后者允许 $m=0$。$A=\varnothing$ 及单点偏序也涵盖在内。主稿内取实对数和极值的输入均要求非空。

## 二、统一上界和概率证明

| 原文 | 核验结果 |
|---|---|
| 主稿 (2)、(3) | `main_A` 从局部菜单得到真实保序单射。$C=2^{45}$，余量是严格大于，$m,h\ge1$。`main_A_finite` 写出原来的闭区间二项和，核对 $m\ge2^{30}$、$30(h-1)\le m-2\lceil m/4\rceil$ 和非严格负荷上界。 |
| 主稿 (4) | `main_A1` 核对 $x=\log_2\Lambda-r_*\ge0$、整个和取上整、$C'=2^{47}$，并将单点分量的零误差合并到同一结论。 |
| 舍入稿 (3) | `tails` 用乘积样本中坏结果的权重和直接复述概率。利用边缘期望等式核对 $\mu=\mathbb E Z$。$0<\epsilon\le1$、$B>0$、$\mu\le2U$，指数中分母为 $8B$。 |
| 局部引理 | `avoid` 用实际共享变量的**其他**事件计数。原接口要求 $d>0$。对 $d=0$，由 $ep\le1$ 得 $p<1$，再由独立性归纳证明全部避开的概率为正，保持原来的数值条件。 |
| 舍入稿 (2) | `supported_matching` 只在正权边上约束测试支持和系数，用零延拓调用 `TestRounding.matching`，再换回原测试。结论给出覆盖左侧的单射、正支撑、匹配不跨块和全部测试的 $7/m^2$ 增量。 |

四轮证明的关键连接已逐项检查。[ProbGroups](../../lean/ProbGroups.lean) 先用左分组给出的右度上界控制第三轮的单项，再按所有块求同组测试总权。[ProbLast](../../lean/ProbLast.lean) 为每对块与组独立抽取一份排列，只读取相应部分。两个左点若选同一右点，则它们的块与组都相同，由同一排列的单射性排除碰撞。最后一轮单个变量的贡献至多 $2/d$，均值上浮至多 $6\epsilon$，最后再加 $\epsilon$。[ProbScale](../../lean/ProbScale.lean) 使用 $n^2(n+2)K$ 的依赖度上界，$n=2^{2m}$，无需对总测试数或块数统一加上界。概率引理的 $m\ge8$ 并不意味着从 8 位起就能满足所需非零权区间。

[TenAssign](../../lean/TenAssign.lean) 将分数菜单和起秩联合取整，[TenRoute](../../lean/TenRoute.lean) 的 `Plan.pick` 显式调用四轮匹配。[TenSweep](../../lean/TenSweep.lean) 将本轮分量和未动分量拆开求和，只在前者使用期望更新恒等式，故逐秩误差按 $7/m^2$ 累加。最终接回骨架并得到 `Admits`。匹配、合法日程和合法标号均由证明内部构造。小 $m$ 和过大 $h$ 可能使 (2) 的前件为空，推论 (4) 仍然成立。

## 三、两类不同的极值

**定理 B。** `bad_eq` 以不存在保序单射重建失败类别。已固定 $r_*=r$，只限定块大小的上界。`main_B` 在 $r\ge2,m\ge256,h\ge4$ 时证明每个失败实例的两条上界，并给出同一个失败容量同时满足两条下界。对位数误差，系数区间是 $[1/2097152,2^{45}]$。对相对损失，系数区间是 $[1/4096,2^{46}]$。见证来自 [LongLower](../../lean/LongLower.lean) 和 [LongExamples](../../lean/LongExamples.lean) 的有限偏序。两个上确界都加入零，`identity` 以该形式核对 $\Delta=1-2^{-E}$，无需假设上确界达到。

**定理 C。** `actual` 直接区分 $\Lambda=2^{r+b}$ 和 $\lceil\log_2\Lambda\rceil=r+b$，用 $d(P)=r+b+D$ 表达附加位数。`actual_eq` 由 `dyadic_iff` 和 $\lceil\log_2\Lambda\rceil\le d(P)$ 证明与库中 `Losses` 等价，排除自然数减法把负值变成零的可能。`maximum` 在 $r\ge0,b\ge2,h\ge1$ 即给出两类的 `IsGreatest`。`main_C` 在原文范围 $r\ge2,b\ge16,h\ge4$ 核对截断 $H=\min(h,2^{r+b})$ 及 $1+\min(H,H^2/b)$，系数区间为 $[1/1048577,2^{48}]$。

- `one_extra` 从 $h=o(\sqrt b)$ 且最终 $h\ge4$ 推出对所有 $r\ge2$ 和两类输入，最大值最终都恰为一。库中的显式门槛是 $(2^{47}h)^2\le b$。
- `leading` 从 $H/b\to\infty$ 推出真实最大值除以 $H$ 趋于一。允许 $r,b,h$ 同时变化，$r$ 可取零或一，使用的是 [TenSharp](../../lean/TenSharp.lean) 的有限误差定理。
- [原审稿第八节](../route.md) 的实对数界不能只从 $H+2\lceil\log_2H\rceil+2$ 的整式上界直接读出。`colour_digits` 回到 [TenColor](../../lean/TenColor.lean) 的原始颜色数 $H(2^b+H)$，用它不超过 $2^{b+1}H^2$ 推导。`precise` 因而得到 $H-b-2\log_2 H-3\le D_{=}\le D_{\lceil\rceil}\le H+2\log_2 H+3$，同时核对两类最大值的大小关系。

## 四、步长 13、原稿复制数和高度

1. [Prob13](../../lean/Prob13.lean) 的 `optimized` 将“最终对每个 $m$”放在全部有限输入的量词外，跨度 $13(h-1)$，折扣 $1-12m^{-3/5}$。另有独立门槛 $m\ge2^{30},m^{1/20}\ge2^{20}$，已证明最终成立。`delta13` 从该预算直接推出 $\Delta$ 的上界。`small_regime` 对 $h=o(\sqrt m)$ 且最终 $h\ge4$，将上界 $13(h-1)W_m/2^m+\epsilon/\sqrt m$ 与主稿第 4 节的显式下界合并，对所有 $r\ge2$ 一致。这里没有证明一般实例的最佳首项系数。
2. 舍入稿第 5 节取 $B=\max(3\cdot2^{N-2},2^N-2-C_{N,k-1})$ 和 $M=\lfloor B/k\rfloor+1$。库中 `LongChains.forbidden_asymptotic` 采用最大可嵌入复制数加一，两种 $M$ 未必相等。`cut5` 在 $2\le k\le N$ 证明原界，$k+2>N$ 的端点用中央带平均值处理。`fail5` 证明原 $M$ 不可嵌入。`low5`、`high5` 用宽度二的分层族和中层系数夹住原 $M$ 的归一化余量。`limit5` 得到原公式指定序列的 $\sqrt{2/\pi}$ 极限。
3. `height_iff` 在每一块内分别禁止 $H+1$ 点链，与源码对外部全集的限制等价。`appendix1` 用实对数上整写出 (A1)，`appendix2` 验证 $m\ge2^{33},\ 1\le H\le h$ 下常数 10000、因子 $\min(h,H\log_2(2h))$ 的充分条件。`appendix3` 验证四点骨架、精确高度、块大小上界、容量等于点数和严格维数障碍。另检查了 `WideLayers.appendix_three` 与 `polynomial_regime`，其余量极限沿 $g=(t-1)\lceil\log_2w\rceil=o(\sqrt N)$ 的所构造族成立。

## 五、结论边界与重放

未发现高严重性或中严重性的数学缺口。需要保留以下范围说明。

- 形式化的概率工具处理有限离散乘积，覆盖本稿的全部抽样。未将任意连续分布的一般集中定理作为本项目结论。高度附录 A.2 的实现采用同步四分和边界计数，核验的是最终充分条件，原文部分中间流量估计没有逐句形式化。
- 普遍最优首项、小参数的匹配下界、任意联合增长的高度与点数依赖仍属原文保留的问题。定理 C 的大分量首项、定理 B 的量级和特定族的极限不能互相替换。
- 证明为有限对象的存在性证明。没有从它们推出通用高效算法，也没有对研究优先权作判断。

在项目 `lean` 目录完成依赖准备和构建后，可单独重放审稿文件。

```sh
lake env lean -s65536 -j2 ../reviews/main/Interface.lean
```

文字和核验代码遵循[项目许可](../../LICENSE)。

Required Notice: Copyright (c) 2026 甄喜亮、胡涵
