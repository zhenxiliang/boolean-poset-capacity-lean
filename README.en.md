# Weak embeddings of finite posets into Boolean lattices

**GPT, 甄喜亮, 胡涵** · Preprint · 13 December 2026 · [中文](README.md)

[Paper in Chinese](paper/capacity.pdf) · [Manuscript](capacity.md) · [LaTeX](paper/capacity.tex) · [Lean theorems](lean/Capacity10.lean) · [Scope](COVERAGE.md)

**Commercial use requires prior authorization.** [Request a commercial license](COMMERCIAL.md) · [Noncommercial terms](LICENSE)

Assign every element of a finite poset a distinct binary string. Whenever $`x<y`$, every bit set to one in the label of $`x`$ must remain one in the label of $`y`$. Incomparable elements may have comparable labels. Write $`d(P)`$ for the minimum number of bits.

**How far can a count of the available labels at each rank underestimate the true minimum?** The paper determines all possible answers at fixed size and rank capacity. A second result quantifies the improvement available from keeping track of comparisons with a specified subset of the poset.

## Eight points, three different answers

The eight binary strings of length three have 1, 3, 3 and 1 labels at successive ranks, where rank counts the ones. The three posets below all fit these rank capacities. They require different numbers of bits once actual labels are assigned.

| Order on eight points | Rank bound | Minimum bits |
| --- | ---: | ---: |
| A four-point chain and four isolated points | 3 | **3** |
| Levels of sizes 1, 2, 3, 1 and one isolated point | 3 | **4** |
| Levels of sizes 1, 3, 3, 1 | 3 | **5** |

In the last two rows, each level is an antichain and every element precedes all elements of higher levels. In the last row, a three-bit encoding would force the second level to use `100`, `010` and `001`. Every point in the third level would then need all three bits to be one. Only `111` qualifies.

Here is a five-bit encoding. The [example program](examples/eight_points.py) checks all three constructions and exhaustively rules out shorter labels.

| Level | Labels |
| :---: | --- |
| Top | `11111` |
| Third | `11100`　`11010`　`11001` |
| Second | `10000`　`01000`　`11000` |
| Bottom | `00000` |

## Two main results

### The exact range at fixed rank capacity

Let $`\rho(P)`$ be the smallest $`m`$ for which elements can be assigned ranks from zero to $`m`$ that increase strictly along the order, using at most $`\binom{m}{j}`$ places at rank $`j`$. For each $`m+1\le N\le 2^m`$, the [rank-capacity theorem](parallel/alternative.md) gives the full interval of possible dimensions.

```math
\{d(P): |P|=N,\ \rho(P)=m\}=\{m,m+1,\ldots,G(N,m)\}.
```

A dynamic program computes the upper endpoint. For **1,024 points with a rank bound of 10 bits, every minimum from 10 through 58 bits occurs**. This quantifies the information lost by ignoring containment between ranks. [Numerical table](records/rank.log) · [Proof map](RANK-MAP.md)

### How much does a prefix assignment capture?

Choose a subset called the skeleton, with no skeleton point strictly between two outside points. Assign distinct order-preserving prefixes to the skeleton and allow fractional assignments of the remaining components to compatible prefixes. Minimize the product of the number of prefixes and the largest expected load on a prefix. Denote the result by $`\Lambda`$.

Let $`r`$ be the shortest prefix length attaining the minimum. Set $`b=\lceil\log_2\Lambda\rceil-r`$ and bound the size of each component of the outside comparability graph by $`h`$. For $`r\ge 2`$, $`b\ge 16`$ and $`h\ge 4`$, put $`H=\min\{h,2^{r+b}\}`$. [Theorem C](capacity.md) gives the sharp order of the worst additive error over the admissible instances.

```math
\max_P\bigl(d(P)-r-b\bigr)\asymp 1+\min\{H,H^2/b\}.
```

The comparison constants are absolute. The size of the skeleton and the number of components may grow with the input.

- When $`h=1`$, the rounded capacity bound is exact.
- If $`4\le h=o(\sqrt b)`$, the worst error is **exactly one bit** for sufficiently large $`b`$.
- If $`\sqrt b\ll H\ll b`$, the worst error has order $`H^2/b`$. When $`H/b`$ tends to infinity, the ratio of the worst error to $`H`$ tends to one.

The upper bound rounds a fractional assignment and matches distinct suffixes while controlling collisions at later ranks. For the lower bound, families of long chains force more labels into the middle ranks than an embedding can accommodate.

## Proofs and scope

| Topic | Manuscript | Lean map |
| --- | --- | --- |
| Prefix capacity and the worst additive error | [Theorems A, A.1, B and C](capacity.md) | [Main results](MAIN-MAP.md) |
| Controlling collisions across prefixes | [Random grouping and rounding](parallel/rounding.md) | [Probability and matching](PROB-MAP.md) |
| Extremal examples | [Obstructions](parallel/obstructions.md) · [Critical window](parallel/critical-chains.md) | [Long chains](LONG-MAP.md) |
| Exact rank spectrum and dynamic programming | [Rank capacity](parallel/alternative.md) | [Rank results](RANK-MAP.md) |

Optimal leading constants in intermediate regimes and some lower bounds for $`h=2,3`$ remain open. The complexity appendix formalizes the reductions, certificates and size bounds. It does not formalize the external hardness results or all machine running-time arguments.

## Reproduction and citation

Run these offline checks from the repository root with Python 3.9 or later. They verify the examples and repeat finite tests including 101,660 transitively closed relations on up to seven points. They do not invoke Lean.

```sh
python3 -B examples/eight_points.py
python3 -B verify.py
```

See the [reproduction guide](VERIFICATION.md) and [archived build and kernel replay](reviews/fresh/README.md) for the 200 project modules.

This preprint has not undergone independent peer review. GPT assisted with the mathematics, writing and formalization. The original code uses PolyForm Noncommercial 1.0.0. The paper and original documentation use CC BY-NC 4.0.

[Citation](CITATION.cff) · [Credits](NOTICE.md) · [Licenses](LICENSE) · [Corrections](CONTRIBUTING.md)
