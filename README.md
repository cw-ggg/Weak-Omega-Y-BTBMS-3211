# 无提取弱岩浆 ω-Y、iBLP 030111 与 BTBMS 3211

## 三个良序的关系

[Lean 主定理](Proof/R5TriFinal.lean#L46)给出了三个良序的精确关系。无提取弱岩浆 ω-Y 的全序型 <i>W</i> 同时等于这两个点的严格初段序型。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/readme-01-dark.svg">
    <img alt="R(030111) = W = ρ_B(3211)." src="equations/readme-01-light.svg">
  </picture>
</p>

这里 <i>R</i> 是原版 iBLP 的秩，ρ<sub>B</sub> 是普通 BTBMS 的秩。两个初段都不含端点。[三个序同构](Proof/R5TriFinal.lean#L55-L66)逐点保秩，使用经典选择。

**定义与证明来源。** 无提取弱岩浆 ω-Y 采用 Phyrion 的[展开](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OmegaY/Expansion/Build.lean#L238-L268)和[生成规则](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OmegaY/Expansion/LegalDynamics.lean#L200)。普通 BTBMS 见 test_alpha0 的[论文](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/paper/BTBMS_Independent_Reconstruction_20261027.pdf)和 zball-bz 的[标准域定义](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Expansion.lean#L240-L247)。原版 iBLP 采用 HZY 的[图操作](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean#L150-L164)和 zball-bz 的[秩函数](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Ranks.lean#L120)。 从有限树读回 iBLP 图的构造出自 [HZY 的论文](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/ard/IBLP.md)。[本文使用的特例与证明范围](TRIAD.md#证明来源与范围)列出了本仓库形式化的部分。

[三域证明与来源](TRIAD.md) · [普通侧主定理](Proof/R5WEquality.lean#L10) · [普通侧证明导读](PROOF.md) · [构建说明](BUILD.md) · [上游来源](SOURCES.md)

## zball 互译算法的部分形式化

zball-bz 提出了[双向算法](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/cpp/src/convert.cpp#L137-L206)和[全域证明稿](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/PROOF.md#L1-L15)。Lean 已把一般实头的双向换算[归约到稳定头](Proof/R5ZCantorLiftBridge.lean#L44)，也给出[只检查稳定头上有限计算的等价判据](Proof/R5ZCantorLiftCriterion.lean#L46)。**仍需证明一般稳定头的读写、递归换算满足判据，以及长正纯链捷径逐项等秩。**

- [自动求值](Proof/R5ZCantorLiftAutomatic.lean#L19-L48)会检查实际子调用是否按原编号严格下降，再为当前输入计算足够的递归深度。它可以返回拒绝。要推出全域等秩，仍须证明[每对原始输入头的检查](Proof/R5ZCantorLiftFrontierDirect.lean#L55-L69)都通过。
- [两族递归输入](Proof/R5ZCantorLiftDeepAutomatic.lean#L27-L45)已证明双向自动换算和绝对等秩。一族允许任意多个并列的偶孩子，另一族再嵌套一层。两族都在 (1,3) 以下。
- [两位种子](Proof/R5ZCantorLiftCofinal.lean) (1,<i>k</i>+3) 在整个弱侧共尾，包含 (1,3)、(1,4)。在单树读写分支上，程序能双向处理全部种子，还允许在同一康托尔正规式中[混合不同高度的种子和已证低段的 ε 叶](Proof/R5ZCantorLiftLineGraph.lean)。
- 按弱侧标准父词的字典序，[两套展开最早分歧于 (1,4)](Proof/R5ZYLiftPositionWeak.lean#L11)。复制两次时，1-Y 得 (1,3,9)，弱岩浆 ω-Y 得 (1,3,10)。弱侧此后[每条基本列子项都触发稳定头解析](Proof/R5ZYLiftPosition.lean#L59)。
- [提升后的整列互译](Proof/R5ZCantorLiftTowerAll.lean)覆盖弱侧 (1,4) 的每一支。程序从两端的原始输入出发，逐字还原，[严格保持整列的次序](Proof/R5ZCantorLiftTowerChildren.lean#L32-L55)。记第 <i>i</i> 支的译表为 <i>T</i><sub>i</sub>，普通侧对应母项的第 <i>j</i> 支为 <i>B</i><sub>j</sub>。两列[严格交错](Proof/R5ZCantorLiftTowerSeparate.lean)，<i>T</i><sub>j+1</sub> < <i>B</i><sub>j</sub> < <i>T</i><sub>j+2</sub>。同号取支永远不会得到该支的译表。
- **[每支与自己的译表等秩](Proof/R5ZCantorLiftTowerExact.lean#L15-L38)。** 对任意支号，正反程序[恰好算出唯一的等秩项](Proof/R5ZCantorLiftTowerExact.lean#L41-L53)。这包括 (1,3,10)。另一个词 (1,3,9) 的[一向秩界](Proof/R5ZHZYMountainJoint.lean)已证，反向仍待证明。
- zball 的[收费转交例](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/PROOF.md#L59-L80) (1,3,10,11,2,5,15,24,51) 现在也能[双向逐字还原](Proof/R5ZCantorLiftSelfRun.lean#L13-L26)。已证[弱词的秩不超过普通译表的秩](Proof/R5ZSelfPeak.lean#L22-L30)。反向界尚待证明。
- [混合正规式](Proof/R5ZTowerMixed.lean#L20-L47)中，每一枚 ε 叶可以独立选择已证低段、两位种子或提升列中的项。程序在这一范围内双向等秩，且[严格保序](Proof/R5ZTowerMixedGraph.lean#L57-L64)。
- [首个未配头的判据](Proof/R5ZCantorLiftFrontierDiagnostic.lean#L25-L68)把全域问题集中到两侧的端点。一般读写的降序、支撑、候选许可和物理比较仍要核实。
- [任意正复制次数的秩](Proof/R5ZFullPairRankPosition.lean)已经在两套 Y 之间对齐。弱岩浆 ω-Y 的 (1,4)[<i>n</i>] 与带提升 1-Y 的 (1,<i>n</i>+2) 同秩。
- 只使用最小双裸字母时，[准确范围](Proof/R5ZCantorQueryFirst.lean#L102)是两侧所有秩低于 ε<sub>ω</sub> 的标准项。
- 允许最小实头构成任意有限深度的树时，[双向互逆、严格保序和逐项等秩](Proof/R5ZCantorSevenDomain.lean#L21-L66)恰好覆盖弱词 (1,2,4,7) 以下及其[普通侧对应点](Proof/R5ZCantorSeventh.lean#L14-L18)以下的全部标准项。这个程序已能处理[秩为 ε<sub>ω</sub> 的 (1,2,4,5)](Proof/R5ZCantorSevenLimit.lean#L72-L98)。
- 允许前两枚实头时，[准确初段](Proof/R5ZSiteTwo.lean#L92-L129)延伸到 (1,2,4,7,7) 以下。进一步使用[实际的升层程序](Proof/R5ZCantorLiftRun.lean)，令 α 为这个端点的秩，则[所有秩低于 α 之后第一个 ε 数的标准项](Proof/R5ZCantorLiftNext.lean#L27-L69)都能双向互译，包含端点本身。这个覆盖结论对任意稳定头解析器都成立。
- 允许任意多个 7 组成实头尾部，再接入首枚族外实头，[两个受限程序](Proof/R5ZSiteRun.lean)的准确截止分别为 (1,2,4,7,8) 和 (1,2,4,7,8,7)，均不含端点。
- 另有基于 Phyrion 两项工作的[独立程序](Proof/R5ZLowEndpoint.lean#L33-L47)，覆盖普通 `311` 及以下，弱侧闭端点为 (1,3,4,2,5,8,10)。

[互译程序、算例和全域条件](CONVERTER.md#全域还需证明什么) · [来源及版本](SOURCES.md) · [重建与审计](BUILD.md)

## 高位种子的双向互译

取 <i>k</i> ≥ 1。把连续 <i>k</i> 列 `(2,2)` 记为 <i>H</i><sub><i>k</i></sub>，在其后添一列 `(2)`。以此为内层的普通森林 <i>L</i><sub><i>k</i></sub> = (0)(1<sup><i>H</i><sub><i>k</i></sub>(2)</sup>) 与弱种子 (1,<i>k</i> + 3) [恰好等秩](Proof/R5HighIntegrate.lean#L57-L63)。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/readme-02-dark.svg">
    <img alt="ρ_ω(1,k + 3) = ρ_B(L_k)." src="equations/readme-02-light.svg">
  </picture>
</p>

例如，弱词 (1,4) 对应普通地址 `3211110100`，弱词 (1,5) 对应 `321121001000`。地址的首位是种子号。每个这样的弱种子的像都严格位于 `3211` 的两个相邻基本列项之间。这些像在 `3211` 以下共尾。

## 种子之后的双向互译

从弱词 (1,4,2,6,4) 出发，每多添一个 4，就在普通侧多添一列 `(1,1)`。两边的秩都变成严格大于原秩的最小 ε 数。记 <i>J</i> = <i>L</i><sub>1</sub>(1,1)，则有以下[等秩对应](TRIAD.md#种子之后的等秩对应)。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/series-example-dark.svg">
    <img alt="(1,4,2,6,4) ↔ J，(1,4,2,6,4,4) ↔ J(1,1)，(1,4,2,6,4,5) ↔ J(3)。" src="equations/series-example-light.svg">
  </picture>
</p>

这组公式对每个 <i>k</i> ≥ 1 都成立。把开头的 (1,4,2,6) 换成 (1,<i>k</i> + 3,2,<i>k</i> + 5)，普通侧相应地从 <i>L</i><sub><i>k</i></sub>(1,1) 开始。在第一个词后添 5 所得的点，其秩是这列 ε 数的上确界，两边的基本列逐项等秩。

还有一族更短的对应。弱词 (1,<i>k</i> + 3,2) 对应 <i>L</i><sub><i>k</i></sub>(1)，两侧的第 <i>n</i> 个子项也[逐项等秩](TRIAD.md#末项为二的对应)。

**末添 6 时，普通侧添一列 `(3,1)`。** 例如，(1,4,2,6,4,6) 对应 <i>J</i>(3,1)。两个点本身以及[所有同下标的基本列项](TRIAD.md#末添-6-与混合列)都等秩。

**末添 7、8 时，普通侧分别添一列 `(3,3)`、`(3,3,3)`。** 两行对应的[母项和每个同下标的子项](TRIAD.md#末添-7-和-8-的逐项对应)也都等秩。例如，(1,4,2,6,4,8) 对应 <i>J</i>(3,3,3)。

**末添 9 时，普通侧添一列 (3<sup>(4)</sup>)。** 例如，(1,4,2,6,4,9) 对应 <i>T</i> = <i>J</i>(3<sup>(4)</sup>)。<i>T</i> 的第 0、1、2 项对应末添 5、7、8 的词。从弱侧下标 1 起，两边的[基本列错开一项](TRIAD.md#末添-9-的母项与基本列)。这给出 <i>J</i> 后添一列、列内含任意正数个父号 3 且都不带附加森林时的弱侧译法。

**末添 8 后有任意长的同步路径。** 取两边相同下标的子项，再按[双头列的规则](TRIAD.md#从末添-8-开始的有限路径)反复截取和展开。程序从一侧的原始输入恢复另一侧，无需提供路径。两边所有第二代都能互译。第一次取正下标时，还覆盖全部第三代。

**代换可以嵌套任意有限次。** 当普通母项的最后一列为指定的双头列时，可以接入同层更低的已配对项。程序从单侧输入[逐层恢复母项和内部数据](TRIAD.md#任意有限次嵌套)。新程序保留 `direct` 的[全部结果](Proof/R5TranslatorNested.lean#L32-L36)，且每一层都有[无穷多个双向新增的点](Proof/R5TranslatorNested.lean#L49-L73)。

### 统一程序的覆盖范围

[`unified`](Proof/R5TranslatorUnified.lean#L15-L26) 把高位代换与局部指数的递归计算合在一起。两个方向都只需给出待译的一侧。程序保留 [`extended` 的每个成功结果](Proof/R5TranslatorUnified.lean#L50-L51)，并在每一层加入[无穷多对新输入](Proof/R5TranslatorUnified.lean#L58-L63)。例如，弱词 `(1,4,2,6,4,7,6)` 现在可以译到普通侧再译回。

**每层都有一整段可译的局部指数。** 设 <i>L</i>(α) 是严格大于 α 的最小 ε 极限。对每个自然数 <i>K</i>，考虑从 `(1,K+4)` 起、到 `(1,K+4,2,K+6,4)` 之前的加法主项。令 δ 为它的[局部指数](TRIAD.md#局部指数和覆盖范围)。若 δ 小于从 1 起有限次迭代 <i>L</i> 的上确界，则两侧的等秩项都能译出。

### 直接计算

```lean
import R5TranslatorSeeds
open R5Translator
open R5Series.Nine (ordinary)

def t := ordinary 0 .mother
def child := BTBMS.expand t 3
def image :=
  unified.toOrdinary [1,4,2,6,4,7,6]

#eval unified.toWeak t
#eval child.bind unified.toWeak
#eval image.bind unified.toWeak
```

前两行输出给出末添 9 的母项和它在普通侧的第 3 个子项所对应的弱词。第三行展示新增输入的往返。

```text
some [1, 4, 2, 6, 4, 9]
some [1, 4, 2, 6, 4, 8, 16]
some [1, 4, 2, 6, 4, 7, 6]
```

每次成功都能恢复标准性、等秩性和[与任一全域序同构的一致性](Proof/R5TranslatorUnified.lean#L17-L26)。程序返回 `none` 表示这次未译出。对二项种子 `(1,n+2)`，程序[恰好只漏掉 `(1,3)`](Proof/R5TranslatorSeeds.lean#L76-L89)。[更高层的双向拒绝点](TRIAD.md#统一程序的边界)也已形式化。全域可计算互译仍是开放问题。

## 原版 iBLP 的地址 `030111`

从原版 iBLP 的 `030` 出发，连续三次取下标 1，得到 `fromLimit 0 [3,0,1,1,1]`。[`address_path`](Proof/R5TriFinal.lean#L28) 验证这条路径。[`ranks`](Proof/R5TriFinal.lean#L68) 证明从 iBLP 直接映到普通 BTBMS，与先经过弱侧再映到普通 BTBMS 得到同一标准式。

从有限树读入原版图的构造归功于 HZY 的[《弱 ω-Y 的 iBLP 地址与有限树读入》](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/ard/IBLP.md)。本仓库取每列固定五叶，证明[逐层严格界与共尾性](Proof/R5TriFinal.lean#L78)，由此补全 <i>W</i> ≤ <i>R</i>(030111)。一般叶数的证明范围见 [TRIAD.md](TRIAD.md)。

## 普通 BTBMS 的地址 `3211`

从 `BTBMS.seed 3` 出发，依次取普通基本列的下标 `2, 1, 1`，得到终点 <i>F</i>。按父列从 1 编号的记法，它写作 `(0)(1^(2,2)(3))`。[`expand3211`](Proof/R5WEquality.lean#L24) 用原始 `BTBMS.expand` 验证了这三步。以下两图分别写出普通侧的等式与序同构。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/rank-dark.svg">
    <img alt="W = ρ_B(F) = ρ_B(3211)，F = (0)(1^(2,2)(3))。" src="equations/rank-light.svg">
  </picture>
</p>

记 <i>Y</i><sub>w</sub> 为所有种子经有限次合法展开生成的弱岩浆词，按字典序排列。记 ℬ<sub>&lt;<i>F</i></sub> 为普通 BTBMS 标准域中严格小于 <i>F</i> 的部分，沿用普通标准域的序。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/isomorphism-dark.svg">
    <img alt="弱岩浆词按字典序排列，与普通 BTBMS 的 F 严格初段序同构。" src="equations/isomorphism-light.svg">
  </picture>
</p>

证明同时给出这个严格初段的良序性，无须假设普通 BTBMS 整体良序或弱 Mahlo 基数存在。

## 种子附近的高位点

普通侧令 <i>L</i> = <i>L</i><sub>1</sub>，再添一列得到 <i>J</i> = <i>L</i>(1,1)。已证明 <i>J</i> 的秩是严格大于 <i>L</i> 的秩的最小 ε 数。[七个普通点的严格次序](TRIAD.md#普通侧的七个点)把它们放在 `3211` 的第零项与第一项之间。

在无提取弱岩浆 ω-Y 中，取 <i>k</i> ≥ 3。[一般展开公式](TRIAD.md#弱侧的一般展开)给出 (1,<i>k</i>,3) 的每个基本列项。第 <i>n</i> 项在 (1,<i>k</i>) 后接 <i>n</i> 对数字，每对的首项依次为 2、4、8、16、…，第二项等于首项的两倍加 <i>k</i> − 2。

例如，(1,4,3)&#91;2&#93; = (1,4,2,6,4,10)。从这里取下标 0，得到 <i>A</i> = (1,4,2,6,4)。对 <i>A</i> 和在它后面分别添加 5 至 9 得到的五个串，已有[任意自然数下标的展开公式](TRIAD.md#弱侧的六组展开)。

## Lean 入口

- 三域序型与三个序同构见 [`endpoint`](Proof/R5TriFinal.lean#L46) 和 [`iblpOmega`、`omegaBTBMS`、`iblpBTBMS`](Proof/R5TriFinal.lean#L55)。
- 弱侧与普通侧的良序、等号与同构存在性见 [`R5WEquality.endpoint`](Proof/R5WEquality.lean#L10)。
- 用经典选择取出的序同构见 [`R5WEquality.iso`](Proof/R5WEquality.lean#L22)。
- 逐点保秩与原始域交叉验算见 [`ranks`](Proof/R5WEqualityAudit.lean#L138) 和 [`original`](Proof/R5WEqualityAudit.lean#L152)。
- `F[n]` 的实际展开和严格共尾性见 [`path`](Proof/R5WEqualityWindowFS.lean#L26) 和 [`cofinal`](Proof/R5WEqualityWindowFS.lean#L44)。
- 各项的秩严格递增，上确界为 <i>W</i>，见 [`increasing`](Proof/R5WEqualityWindowRank.lean#L37) 和 [`supremum`](Proof/R5WEqualityWindowRank.lean#L56)。
- 普通侧各层的地址、首代和秩界见 [`generated`、`first`](Proof/R5TriProbePath.lean#L77) 和 [`bounds`](Proof/R5TriProbeRank.lean#L52)。
- 各弱种子和普通森林同下标子项的严格比较见 [`all_children`、`all_seeds`](Proof/R5HighLow.lean#L15-L29)。
- 高位种子等秩见 [`seed`](Proof/R5HighIntegrate.lean#L57)，同一个同构在各层的取值见 [`endpoint`](Proof/R5HighIntegrateTranslate.lean#L103)。
- 种子之后的逐点等秩见 [`jump_eq` 与 `J_shift`](Proof/R5SeriesMatch.lean#L29-L44)、[`m_row` 与 `m_value`](Proof/R5SeriesRise.lean#L25-L33)，末添 6 的情形见 [`six_children` 与 `six_eq`](Proof/R5SeriesSixMatch.lean#L110-L128)。
- 末添 7 和 8 的情形分别见 [`seven_children` 与 `seven_eq`](Proof/R5SeriesSeven.lean#L99-L104)、[`eight_children` 与 `eight_eq`](Proof/R5SeriesEight.lean#L85-L90)。
- 末添 9 的对应见 [`nine_eq`](Proof/R5SeriesNine.lean#L74) 和 [`first_Y` 与 `first_B`](Proof/R5SeriesNineRun.lean#L49-L53)。
- 统一程序与序同构的一致性见 [`extended_translated`](Proof/R5TranslatorNested.lean#L23-L25)。

## 构建与复验

使用 Lean 4.33.1 和 Python 3.12 或更高版本。在仓库根目录按 [BUILD.md](BUILD.md) 准备固定源码、设置 `MATHLIB` 和 `LIBS`、构建上游依赖，再运行

```bash
python3 -B scripts/verify.py -j 4
```

[清单](PROOF.sha256)覆盖 `Proof/` 中的本地模块。复验脚本重新编译，检查公理依赖，联合重放模块，再从空环境重放主定理的实际依赖。主定理仅使用 `propext`、`Classical.choice` 和 `Quot.sound`。
