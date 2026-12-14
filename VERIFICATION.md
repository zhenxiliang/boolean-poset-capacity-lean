# 复现指南

[中文首页](README.md) · [English](README.en.md) · [形式化覆盖范围](COVERAGE.md) · [审查报告](REVIEW.md)

## 离线检查

使用 Python 3.9 或更高版本，在仓库根目录运行。下列命令只依赖标准库。

```sh
python3 -B examples/eight_points.py
python3 -B verify.py --quick
python3 -B verify.py
python3 -B reviews/fresh/report.py
```

第一条命令依次得到 3、4、5 位。每一位上取值为 1 的点组成上集。程序先检查给出的标签，再枚举上集，判断更少的坐标能否区分每一对点。重复坐标不能增加区分能力，因此只需枚举不同的划分。

快速模式核对 [SHA256SUMS](SHA256SUMS)、相对链接、200 个 Lean 模块的导入关系及证明源码清单。普通模式另运行 [长链构造](checks/long_chains.py) 与 [偏序枚举](checks/rank.py)，将结果逐行对照 [长链记录](records/long_chains.log) 和 [秩容量记录](records/rank.log)。最后一条命令独立读取两份既有重放记录，输出应与 [summary.json](reviews/fresh/summary.json) 一致。GitHub Actions 只运行离线检查。

## 编译 Lean

[项目清单](CODE.sha256)固定 199 个数学模块、一个依赖审计模块和三份环境文件。原始构建采用 Lean 4.19.0 和[固定版本的 Mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b)。审查记录对应该版本。另做严格验证时应注意后续上游的 [Nat.pow 修复 #8060](https://github.com/leanprover/lean4/pull/8060)，并注明所用检查器及补丁状态。

安装 Git 和 [elan](https://github.com/leanprover/elan)，在仓库根目录执行以下命令。首次准备第三方依赖需要联网。

```sh
cd lean
lake exe cache get
cd ..
python3 -B verify.py --quick --lean --jobs 3
```

此命令在临时目录重新编译项目源码，并检查公理清单、补充命题与外部接口。如需同时执行有限检查、重编和内核重放，可直接运行以下命令。

```sh
python3 -B verify.py --kernel --jobs 3
```

[归档重放](reviews/fresh/README.md)覆盖了 43,932 项安全声明及依赖。这个数字包括外部依赖。独立复述的命题、负对照和补充算例另见[核心接口](reviews/main/README.md)与[扩展接口](reviews/extensions/README.md)。源码摘要与记录比对不等于运行新的 Lean 构建。

## 论文排版

[主稿 PDF](paper/capacity.pdf)以 [Markdown 正文](capacity.md)为基础排版，附[可编辑的 LaTeX 源文件](paper/capacity.tex)。四篇配套稿保留在 [随机取整](parallel/rounding.md)、[极值构造](parallel/obstructions.md)、[临界窗口](parallel/critical-chains.md)和[秩容量](parallel/alternative.md)中。

使用 Tectonic、ReportLab 和 pypdf 在仓库根目录运行以下命令。生成文件包含页眉、页码和文档元数据。字体和 TeX 依赖版本会影响分页与文件摘要。

```sh
python3 paper/build.py
```
