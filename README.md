# 无提取弱岩浆 ω-Y 在普通 BTBMS 中的精确位置

无提取弱岩浆 ω-Y 的整个标准域，与普通 BTBMS 中严格小于 `3211` 的全部标准式序同构。记弱侧全序型为 <i>W</i>，普通侧的严格初段秩为 ρ<sub>BTBMS</sub>。Lean 已证明以下等式。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/rank-dark.svg">
    <img alt="W = ρBTBMS(3211)，其中 3211 表示 (0)(1^(2,2)(3))" src="equations/rank-light.svg">
  </picture>
</p>

[主定理](Proof/R5WEquality.lean#L10) · [中文证明导读](PROOF.md) · [构建说明](BUILD.md) · [上游来源](SOURCES.md)

## `3211` 是哪个点

从 `BTBMS.seed 3` 出发，依次取普通基本列的下标 `2, 1, 1`，得到终点 <i>F</i>。按父列从 1 编号的记法，它写作 `(0)(1^(2,2)(3))`。[`expand3211`](Proof/R5WEquality.lean#L24) 用原始 `BTBMS.expand` 验证了这三步。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/isomorphism-dark.svg">
    <img alt="所有种子生成的弱岩浆词按字典序排列，与普通 BTBMS 标准域中 F 的严格初段序同构" src="equations/isomorphism-light.svg">
  </picture>
</p>

左侧取所有种子经有限次合法展开得到的弱岩浆词，按字典序排列。右侧不含 <i>F</i> 本身。证明同时给出这个严格初段的良序性，无须假设普通 BTBMS 整体良序或弱 Mahlo 基数存在。

## Lean 入口

```lean
import R5WEquality

#check @R5WEquality.endpoint
#check @R5WEquality.equality
#check @R5WEquality.iso
#print axioms R5WEquality.endpoint
```

| 要核对的结论 | 源码 |
|---|---|
| 从原始类型同时取得良序、等号与同构存在性 | [`R5WEquality.endpoint`](Proof/R5WEquality.lean#L10) |
| 用经典选择取出的序同构 | [`R5WEquality.iso`](Proof/R5WEquality.lean#L22) |
| 逐点保秩与原始域交叉验算 | [`ranks`](Proof/R5WEqualityAudit.lean#L138) 和 [`original`](Proof/R5WEqualityAudit.lean#L152) |
| `F[n]` 的实际展开和严格共尾性 | [`path`](Proof/R5WEqualityWindowFS.lean#L26) 和 [`cofinal`](Proof/R5WEqualityWindowFS.lean#L44) |
| 各项的秩严格递增，上确界为 <i>W</i> | [`increasing`](Proof/R5WEqualityWindowRank.lean#L37) 和 [`supremum`](Proof/R5WEqualityWindowRank.lean#L56) |

## 如何复验

使用 Lean 4.33.1 和 Python 3.12 或更高版本。在仓库根目录按 [BUILD.md](BUILD.md) 准备固定源码、设置 `MATHLIB` 和 `LIBS`、构建上游依赖，再运行

```bash
python3 -B scripts/verify.py -j 4
```

[清单](PROOF.sha256)覆盖 `Proof/` 中的 699 个本地模块。复验脚本重新编译，检查公理依赖，联合重放模块，再从空环境重放主定理的实际依赖。主定理仅使用 `propext`、`Classical.choice` 和 `Quot.sound`。
