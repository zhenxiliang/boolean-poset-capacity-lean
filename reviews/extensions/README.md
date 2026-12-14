# 极值构造、临界窗口与秩容量的独立 Lean 审阅

2026 年 12 月 13 日。覆盖[极值构造](../../parallel/obstructions.md)、[临界窗口](../../parallel/critical-chains.md)、[秩容量](../../parallel/alternative.md)和[秩容量审稿 R1–R3](../rank.md)。本次由独立智能体核对冻结版的定义、假设、结论与关键证明步骤。核心 [CODE.sha256](../../CODE.sha256) 文件自身的 SHA-256 为 `65a1677b04708e2616097d1c2166553767312bd435ea940f9521e8e1fbea6163`。未编辑核心源码。

**结论**　未发现使上述数学主结论失效的定义错位、循环论证或残留的离散装填假设。两项 NP 完全性声明的形式化边界见下文。原纸稿中“未作 Lean 形式化”记述的是当时的状态。

[AuditE.lean](AuditE.lean) 导入 `Capacity10`，写出 27 个审查定理。它们改变或展开陈述，部分直接从原库组合出更具体的结果。全部通过，另查了原库的 `BoxesGap.linear_gap`。这 28 次 [依赖输出](AuditE.txt) 仅列出 `propext`、`Classical.choice`、`Quot.sound`。此处使用已有编译产物检查数学接口。独立重建和内核重放另见[重建记录](../fresh/summary.json)。

## 临界窗口与概率拼接

1. [LongFinal](../../lean/LongFinal.lean) 第 32、44、59、66、75 行分别用 `Slots.discrete` 闭合 `criterion`、`continuous_allocation`、`critical_window`、`critical_capacity`、`critical_skeleton`。中间引理确有 `discrete : DiscreteClaim` 参数。[TenDiscrete](../../lean/TenDiscrete.lean) 第 65–73 行以 `tracks`、`need_upper`、`Moment.ready`、`stitch`、`need_lower` 证明该命题。审查文件中的 `cuts`、`allocation_real`、`window`、`critical_budget` 都无此参数。
2. `cuts` 的量词是存在一列各组复制数，使复制数除以中央层宽趋于给定系数，且最终同时实现指定长度。单射的定义域是所有组、拷贝及链内位置组成的依赖和。单射跨组生效，同一条链按真包含增长。充要条件对每个非空子集检验勒贝格积分。非严格割通过缩小系数和对角选取实现。[LongAttain](../../lean/LongAttain.lean) 单独处理空组族。此处不保证任意预先指定的取整数列都可达。
3. [LongAllocation](../../lean/LongAllocation.lean) 以所给积分严格为正排除不可积函数被记为零的退化情况。先得到子集割，再用 [LongBins](../../lean/LongBins.lean) 和 [TenTracks](../../lean/TenTracks.lean) 转到具体的互不相交秩箱。整数参数 $q$ 和各组路线数在维数趋于无穷前已固定。经过同一秩的路线总数受该秩容量约束。每组的取整与累计误差合并在 `need_upper` 中控制。
4. [TenPaint](../../lean/TenPaint.lean) 给每个集合只抽一种颜色或留白。[TenError](../../lean/TenError.lean) 对相邻秩用共同邻点数至多一的协方差界。[TenDrift](../../lean/TenDrift.lean) 对隔秩情形用二次量级度数的估计。行列误差合并后直接推出每个子集的 Hall 亏损界。[OrdStitchHall](../../lean/OrdStitchHall.lean) 若亏损为 $d$，便加入 $\lfloor d\rfloor$ 个虚拟位置，再删去虚拟匹配。审查定理 `expected_shortfall` 进一步把误差界改写成**真正匹配的期望漏配数**。对各集合独立染色，假定每层内取指定颜色的概率一致，两层该色的期望大小均为 $W_N/q$。在两层秩满足 $\lfloor N/4\rfloor\le l<r\le N-\lfloor N/4\rfloor$，$N\ge32$、正整数 $q$ 时，界为 $2W_N(1+128q+8q(2+5q+q^2))/N$。该界允许相邻和隔秩。它使用库中的等额颜色，不对任意实数颜色系数声称纸稿的逐点数值常数。
5. [OrdStitch](../../lean/OrdStitch.lean) 由颜色恢复组与路线，由集合的秩恢复位置，再用同层单射识别拷贝。[LongCriticalPacking](../../lean/LongCriticalPacking.lean) 取长 $(q_g+1)k$ 的链放置 $q_g$ 份，涉及空集和全集时总损失至多两份。所取长度比纸稿的最低长度多一点，同属指定归一化极限。
6. `window` 展开了 $T$ 为 $[z,\infty)$ 上的高斯尾积分，同时验证自由最大数、固定标签最大数、半开区间上的实际最小值、两支公式和容量损耗。临界根与大分支方程的唯一性分别由 [LongCritical](../../lean/LongCritical.lean) 的 `crossing`、`above` 给出。[LongDecimal](../../lean/LongDecimal.lean) 夹定 $0.7515<c_*<0.7525$。临界相等时走第一支。[LongGroups](../../lean/LongGroups.lean) 在第二组权重为零时退回单组，省去了零权组的正性问题。

## 长链和重新选骨架

- [LongFamily](../../lean/LongFamily.lean) 的 `Original k M` 使用 `false`。两个骨架二点链彼此无关，行的前半低于 $p,q$，后半高于 $u,v$，同行全部递增。主稿另设的公共最小点条件没有混入。`max_explicit` 验证 $N>0,k>0$ 时的极大值针对 $N+1$ 位真实保序单射。[LongRows](../../lean/LongRows.lean) 的 `standard_iff` 逐项核对四个规定标签。
- [LongMaximum](../../lean/LongMaximum.lean) 的移位切口在 $t<k$、$k+t-1\le N+1$ 有效，两端各至少两层时再扣二。式 (2) 下界保留了更紧的 $(k-1)^2$ 项。[LongError](../../lean/LongError.lean) 的 `slack_error` 覆盖标准最大数至自由最大数加一，绝对误差至多 $4k^2/N$，要求 $k\ge2,k^2\le N$。
- 审查定理 `cutoff_slack` 直接核对第 3 节指定的截断。设 $m\ge256,h\ge4,N=m+1,k=\min(\lfloor h/2\rfloor,\lfloor\sqrt N\rfloor)$，取第一次失败的复制数 $M=M_{N+1}(k)+1$。对原四点骨架，外部分量大小至多 $h$，最短最优前缀长为二，不能嵌入 $B_{N+1}$，且
  $$\min(1,h/\sqrt m)\le768\left(1-\frac{\Lambda}{2^{N+1}}\right).$$
  常数 768 是本次核验给出的一个可用常数。
- [LongSkeleton](../../lean/LongSkeleton.lean) 的 `alternate_skeleton` 对每个分块都给出式 (9)。`budget_max` 用分块不变性把最大值写成遍历所有骨架、每个补集只用一块的实际最大值。没有额外要求候选骨架满足无跨越条件。`small_budget`、`critical_budget` 的预算均为 $C_N/(M_{N+1}(k)+1)\to0$。前者使用 $\sqrt{N+1}/(k-1)$ 归一化，后者用未放大的相对损耗。固定临界常数 $c>0$，不推出 $c$ 趋零或趋于无穷时的一致误差。

## 高度二

[TenTwo](../../lean/TenTwo.lean) 将不同份设为互不可比，同一份中任一下点严格低于任一上点。`all_skeletons` 在 $M,b\ge1, |S|\le\lfloor M/16\rfloor$ 下验证所有分块的容量均等于实际基数，并核对单份维数的二次幂修正。`true_max` 检验允许零份的精确最大值。[TenCopies](../../lean/TenCopies.lean) 的上界使用自然数截断 $b-S_l(u)$，在截断生效时纸稿上界自动成立。下界要求 $0<u\le l$，$u=0$ 无法满足 $2b\le\binom lu$。

`height_two_limit` 用展开的二进熵、唯一根与真实极值函数重述式 (7)。`eventual_nonzero` 另证极值复制数最终为正，排除 $\log 0$ 的约定影响极限。`separate_tests` 展开 [OrdBoxesGap](../../lean/OrdBoxesGap.lean) 的 `Pass`。同一赋秩同时满足每秩容量和上下锥约束。真实维数超过 $2l$ 的同时，较短维数 $2\lfloor cl\rfloor$ 已通过全部单项检查，且 $c<1$。没有把各项通过解释为同一个真实嵌入存在。

## 秩容量、R1–R3 及附录

- `bins` 直接检验严格赋秩及各纤维大小。`spectrum_dp` 对 $m+1\le N\le2^m$ 将真实维数值域上端接到 [TenDP](../../lean/TenDP.lean) 的 `compressed`。其 `rows_sound` 与 `rows_dominate` 保证按状态只留最少点数的剪枝正确。`G_three` 另对两内层的九种选择逐项推得 $G(N,3)=\lfloor N/2\rfloor+1$，覆盖正文列出的五项。`by_height` 使用非负整数改写，避免对可能为负的 $N-(q+1)h$ 先作自然数截断。
- `R1` 明列三组等价存在命题。给定前缀最小值和 $m\le\rho$、再固定 $\rho=r+m$、再固定高度与 $e=d$，均得同一整数区间，含 $r=0$ 或 $m=0$。`R2` 未假定内部偏序非空，首末层为非空不交反链，恰删去多点端层。`R3` 用最大秩容量和的实际最大值表述，$m=t+1$，高度 $s+1$，精确保留左侧严格不等号。高度一另由 `height_one` 处理。$s\ge2$ 时 [OrdCriticalSpan](../../lean/OrdCriticalSpan.lean) 还给出同批参数上 $e=s$ 的见证。
- `full_row` 将满秩修正写成“存在 $j$ 使 $m=2^j$”。`linear` 以实际维数 $d(T_m)$ 写出附录 A 的线性项。[OrdLinear](../../lean/OrdLinear.lean) 的均匀分布使用全行 $m+1$ 项，取整和除以 $m$ 的极限为 $1/2$。两种归一化相差趋于一的因子。
- 附录 B 的 `clique` 把 `Yes` 展开成顶点集的每个二元子集都来自边表。输入边互异且均为二元集，$2\le k\le v$ 且 $\binom k2\le w$。输出为实际偏序，大小 $2^m\le64(v+w+2)^2$，高度 $m+1$，且 $\rho$ 恰为 $m$ 或 $m+1$。[OrdClique](../../lean/OrdClique.lean) 对允许区间严格分离的点直接加入先后关系，比纸稿所列生成边更强。[OrdCliqueProof](../../lean/OrdCliqueProof.lean) 同时证明可行赋秩的强制性及有团时构造，故这一变体保持判定等价。`amplification_exact` 对有全局最小和最大点的偏序检验 $d(T_m)+2$ 份序和的大小与判定阈值，已展开为乘积目标上的真实单射。
- 单独复核了 [ExactTable](../../checks/ExactTable.lean) 和 [SharpLog](../../checks/SharpLog.lean)。前者以二项式相邻项递推和已证等价的快速取整，用 `decide +kernel` 验证式 (6) 后全部 14 项。[补充检查](Supplement.lean.inc) 将表值改写为 $d(T_m)$，将后者的界展开为
  $$\left|\sum_{j=0}^n\ln\binom nj-\left(\tfrac12n^2-\tfrac12n\ln n+(1-c)n\right)\right|\le |c|+2+2\ln n,\qquad n\ge1,\quad c=\tfrac12\ln(2\pi).$$
  [五次依赖输出](Supplement.txt) 均只有同样的三项标准公理。

## 边界和复验

1. 冻结核心覆盖受限图输入的数学归约、饱和承诺、放大、规模界和证书条件。另行核验了核心外的补充文件 [AllGraphs](../../checks/AllGraphs.lean)，其 `GraphCheck.unrestricted` 对全部显式有限简单图和任意自然数 $k$ 成立。顶点表允许空图与孤立点，边表由互异二元集组成。仅按大小分支，$k>v$ 或 $\binom{k}{2}>w$ 时转为固定否例，满足两项大小限制且 $k<2$ 时转为固定是例，其余输入保留。所得偏序的参数 $m$ 取自转换后的实例，点数 $2^m\le64(v+w+9)^2$，高度 $m+1$，有 $k$ 团当且仅当 $\rho=m$，无 $k$ 团当且仅当 $\rho=m+1$。该文件已单独编译通过，依赖仅含上述三项标准公理。仍未形式化计算模型、源问题的 NP 完全性及构造和验证的多项式时间证明。第 4 节的状态格和候选转移计数也不能直接等同于给定 Lean `Finset` 实现的实际运行步数或位复杂度。
2. 检查关注最终数学命题。替代证明没有逐条核验稿中所有中间表达，例如任意实数颜色概率的原数值常数、零一凸组合的有限化、以 0.66 分段的粗小数和附录 A 的复指数求和路线。附录 C 的 Python 实现与运行日志、外部引文、优先权均不在此次 Lean 审阅内。
3. 以下命令在已有 `Capacity10` 编译产物的 `lean/` 目录复查接口。补充片段需要置于两份补充检查之后。

```sh
lake env lean -s65536 ../reviews/extensions/AuditE.lean
{
  cat ../checks/ExactTable.lean
  sed '/^import Capacity10/d' ../checks/SharpLog.lean
  cat ../reviews/extensions/Supplement.lean.inc
} | lake env lean -s65536 --stdin
```
