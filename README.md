# 无提取弱岩浆 ω-Y、iBLP 030111 与 BTBMS 3211

## iBLP 更新

在原有的普通 BTBMS `3211` 等式上，新增了原版 iBLP `030111` 的 [Lean 4 证明](Proof/R5TriFinal.lean#L46)。无提取弱岩浆 ω-Y 的全序型 <i>W</i> 同时等于这两个点的严格初段序型。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/readme-01-dark.svg">
    <img alt="R(030111) = W = ρ_B(3211)." src="equations/readme-01-light.svg">
  </picture>
</p>

这里 <i>R</i> 是原版 iBLP 的秩，ρ<sub>B</sub> 是普通 BTBMS 的秩。两个初段都不含端点。[三个序同构](Proof/R5TriFinal.lean#L55-L66)逐点保秩，使用经典选择。

[三域证明与来源](TRIAD.md) · [普通侧主定理](Proof/R5WEquality.lean#L10) · [普通侧证明导读](PROOF.md) · [构建说明](BUILD.md) · [上游来源](SOURCES.md)

## 原版 iBLP 的地址 `030111`

从原版 iBLP 的 `030` 出发，连续三次取下标 1，得到 `fromLimit 0 [3,0,1,1,1]`。[`address_path`](Proof/R5TriFinal.lean#L28) 验证这条路径。[`ranks`](Proof/R5TriFinal.lean#L68) 证明从 iBLP 直接映到普通 BTBMS，与先经过弱侧再映到普通 BTBMS 得到同一标准式。

从有限树读入原版图的构造归功于 HZY 的[《弱 ω-Y 的 iBLP 地址与有限树读入》](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/ard/IBLP.md)。本仓库取每列固定五叶，证明[逐层严格界与共尾性](Proof/R5TriFinal.lean#L78)，由此补全 <i>W</i> ≤ <i>R</i>(030111)。一般叶数的证明范围见 [TRIAD.md](TRIAD.md)。

## 普通 BTBMS 的地址 `3211`

从 `BTBMS.seed 3` 出发，依次取普通基本列的下标 `2, 1, 1`，得到终点 <i>F</i>。按父列从 1 编号的记法，它写作 `(0)(1^(2,2)(3))`。[`expand3211`](Proof/R5WEquality.lean#L24) 用原始 `BTBMS.expand` 验证了这三步。以下两图分别写出普通侧的等式与序同构。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/rank-dark.svg">
    <img alt="W = ρBTBMS(3211)，其中 3211 表示 (0)(1^(2,2)(3))" src="equations/rank-light.svg">
  </picture>
</p>

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/isomorphism-dark.svg">
    <img alt="所有种子生成的弱岩浆词按字典序排列，与普通 BTBMS 标准域中 F 的严格初段序同构" src="equations/isomorphism-light.svg">
  </picture>
</p>

左侧取所有种子经有限次合法展开得到的弱岩浆词，按字典序排列。右侧不含 <i>F</i> 本身。证明同时给出这个严格初段的良序性，无须假设普通 BTBMS 整体良序或弱 Mahlo 基数存在。

## Lean 入口

```lean
import R5TriFinal

#check @R5TriFinal.endpoint
#check @R5TriFinal.sharp
#check @R5TriFinal.cofinal
#print axioms R5TriFinal.endpoint

#check @R5WEquality.endpoint
#check @R5WEquality.equality
#check @R5WEquality.iso
#print axioms R5WEquality.endpoint
```

| 要核对的结论 | 源码 |
|---|---|
| 三域序型与三个序同构 | [`endpoint`](Proof/R5TriFinal.lean#L46) 和 [`iblpOmega`、`omegaBTBMS`、`iblpBTBMS`](Proof/R5TriFinal.lean#L55) |
| 弱侧与普通侧的良序、等号与同构存在性 | [`R5WEquality.endpoint`](Proof/R5WEquality.lean#L10) |
| 用经典选择取出的序同构 | [`R5WEquality.iso`](Proof/R5WEquality.lean#L22) |
| 逐点保秩与原始域交叉验算 | [`ranks`](Proof/R5WEqualityAudit.lean#L138) 和 [`original`](Proof/R5WEqualityAudit.lean#L152) |
| `F[n]` 的实际展开和严格共尾性 | [`path`](Proof/R5WEqualityWindowFS.lean#L26) 和 [`cofinal`](Proof/R5WEqualityWindowFS.lean#L44) |
| 各项的秩严格递增，上确界为 <i>W</i> | [`increasing`](Proof/R5WEqualityWindowRank.lean#L37) 和 [`supremum`](Proof/R5WEqualityWindowRank.lean#L56) |
| 普通侧各层的地址、首代和秩界 | [`generated`、`first`](Proof/R5TriProbePath.lean#L77) 和 [`bounds`](Proof/R5TriProbeRank.lean#L52) |
| 各弱种子和普通森林同下标子项的严格比较 | [`all_children`、`all_seeds`](Proof/R5HighLow.lean#L15-L29) |

[跨系统逐项比较](TRIAD.md#同下标的跨系统严格比较)覆盖所有自然数下标，包括零。升至种子时已证明一个方向的非严格界。

## 两侧的高位点

普通侧令 <i>L</i> = <i>L</i><sub>1</sub>，再添一列得到 <i>J</i> = <i>L</i>(1,1)。已证明 <i>J</i> 的秩是严格大于 <i>L</i> 的秩的最小 ε 数。[七个普通点的严格次序](TRIAD.md#普通侧的七个点)把它们放在 `3211` 的第零项与第一项之间。

弱侧已对 <i>A</i> = (1,4,2,6,4) 及其后添 5 至 9 的每个串，给出[任意自然数下标的展开公式](TRIAD.md#弱侧的六组展开)。这两组结果分别在各自的标准域内成立。

## 构建与复验

使用 Lean 4.33.1 和 Python 3.12 或更高版本。在仓库根目录按 [BUILD.md](BUILD.md) 准备固定源码、设置 `MATHLIB` 和 `LIBS`、构建上游依赖，再运行

```bash
python3 -B scripts/verify.py -j 4
```

[清单](PROOF.sha256)覆盖 `Proof/` 中的本地模块。复验脚本重新编译，检查公理依赖，联合重放模块，再从空环境重放主定理的实际依赖。主定理仅使用 `propext`、`Classical.choice` 和 `Quot.sound`。
