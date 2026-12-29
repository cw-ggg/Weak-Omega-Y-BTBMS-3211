# 无提取弱岩浆 ω-Y 的全序型与两个严格初段

[**`R5TriFinal.endpoint`**](Proof/R5TriFinal.lean#L46) 在 Lean 中无条件证明

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/triad-01-dark.svg">
    <img alt="R(030111) = W = ρ_B(3211)." src="equations/triad-01-light.svg">
  </picture>
</p>

这里 <i>W</i> 取整个弱侧生成域。两端的秩均计入所有严格前驱，排除端点自身。三个域按各自原有的序关系两两序同构。

| 域 | 如何找到端点和读取序型 |
|---|---|
| 原版 iBLP | 从 `IBLP.D` 即 `030` 连取三次 `[1]`，得到 <i>J</i> = 030111，即 `fromLimit 0 [3,0,1,1,1]`。[`address_path`](Proof/R5TriFinal.lean#L28) 给出路径。[`strict_rank`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Ranks.lean#L77-L125) 把 <i>R</i>(<i>J</i>) 识别为满足 `keys X < keys J` 的所有标准图按键排序的序型。 |
| 无提取弱岩浆 ω-Y | 取所有种子 (1,<i>D</i> + 2) 及其经有限次合法展开得到的词，按字典序排列。Phyrion1343 的 [`Before`、`omegaType` 和 `b`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/OmegaPTO/Native.lean) 分别给出关系、全序型 <i>W</i> 和种子秩 <i>b</i><sub><i>D</i></sub>。 |
| 普通 BTBMS | 从 `BTBMS.seed 3` 按 `2, 1, 1` 调用 `BTBMS.expand`，得到 <i>P</i> = 3211，一基写作 `(0)(1^(2,2)(3))`。[`expand3211` 与 `wellOrder3211`](Proof/R5TriFinal.lean#L31-L38) 核对路径并证明[标准域的序 `Std.lt`](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Statement.lean#L30)限制在 <i>P</i> 以下是良序。 |

[`iblpOmega`、`omegaBTBMS` 和 `iblpBTBMS`](Proof/R5TriFinal.lean#L55-L65) 给出三个同构。[`ranks`](Proof/R5TriFinal.lean#L68) 证明经弱侧复合得到同一个普通式，三处严格前段秩相同。同构使用经典选择，未给出可计算的记号翻译或基本列逐项对应。证明无需普通 BTBMS 整体良序或弱 Mahlo 假设。

## 证明来源与范围

HZY 的[原版 iBLP 形式化](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean)给出原操作和 `030` 以下的良基性。zball-bz 的[上界证明](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/WeakBounds.lean#L35-L46)已有 <i>R</i>(<i>J</i>) ≤ <i>W</i>。[有限树定理 `measure`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreeSentinel.lean#L60) 在初帧对下降关系 `Down` 可及的条件下，给出永久名序型的上界。

**将有限树下降读回原版图的数学构造归功于 HZY**，见[《弱 ω-Y 的 iBLP 地址与有限树读入》](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/ard/IBLP.md) §§2–10。本仓库形式化了每列固定五叶的情形，证明 <i>W</i> ≤ <i>R</i>(<i>J</i>)。普通侧等式直接引用本仓库的 [`R5WEquality.endpoint`](Proof/R5WEquality.lean#L10)，详见[普通侧证明](PROOF.md)。[来源表](SOURCES.md)列出构建使用的版本。

## 固定五叶为何足够

写 <i>X</i>&#91;<i>n</i>&#93; 表示原生 `IBLP.op X n`。<i>F</i><sub><i>K</i></sub> 是在 `01` 后添 <i>K</i> 条同父行 (2,3,4,5 + <i>j</i>)/2，其中 0 ≤ <i>j</i> &lt; <i>K</i>。[原版入口](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/At02.lean#L12-L13)和[基本列公式](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Seeds.lean#L13-L21)给出

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/triad-02-dark.svg">
    <img alt="F_0 = 01 = J[0][0], F_1 = 02 = J[0], J[1] = J[2] = F_2." src="equations/triad-02-light.svg">
  </picture>
</p>

[基本列的其余各项](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Seeds.lean#L106-L118)有 <i>J</i>&#91;<i>K</i>&#93; = <i>F</i><sub><i>K</i></sub>（<i>K</i> ≥ 2），故 <i>R</i>(<i>J</i>) = sup<sub><i>K</i>≥2</sub><i>R</i>(<i>F</i><sub><i>K</i></sub>)。上游另证了[前两层的秩](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/OneYExact.lean#L34)为 <i>R</i>(<i>F</i><sub>0</sub>) = <i>b</i><sub>1</sub>、<i>R</i>(<i>F</i><sub>1</sub>) = <i>b</i><sub>2</sub>。

令 μ(<i>K</i>,1) 为[永久名序 `Fair.Lt K 0`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/OmegaPTO/FairExact.lean#L12) 的序型。[`sharp` 与 `cofinal`](Proof/R5TriFinal.lean#L78-L88) 给出

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/triad-03-dark.svg">
    <img alt="b_K ≤ μ(K,1) &lt; R(F_K[8]) &lt; R(F_K) &lt; b_(K+2) (K ≥ 1)," src="equations/triad-03-light.svg">
  </picture>
</p>

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/triad-04-dark.svg">
    <img alt="supK ≥ 1μ(K,1) = W = supK ≥ 1R(F_K[8])." src="equations/triad-04-light.svg">
  </picture>
</p>

关键是[提高一维](Proof/R5TriTargetLimit.lean#L11)。在维数 <i>K</i> − 1 上，所有有限轮的永久名序型的上确界至少为 <i>b</i><sub><i>K</i></sub>。由 [`mu_arity`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/OmegaPTO/Minimum.lean#L86)，这些序型逐项至多为 μ(<i>K</i>,1)。所以只需实现单轮。种子秩在 <i>W</i> 中共尾，对 <i>K</i> 取上确界即得 <i>W</i> ≤ <i>R</i>(<i>J</i>)。两列各自严格递增的证明见[共尾列比较](Proof/R5TriTargetCofinal.lean)。

HZY 论文式（1）取任意 <i>r</i> ≥ 0，每列 2<i>r</i> + 5 叶，从 <i>F</i><sub><i>K</i></sub>&#91;2<i>r</i> + 8&#93; 启动。这里构造了 <i>r</i> = 0 的启动。一般情形的 [`Start.strict`](Proof/R5TriTargetRank.lean#L56) 和 [`Start.interval`](Proof/R5TriTargetLimit.lean#L42) 仍要求相应的启动与下降证明。本仓库未据此证明一般的逐层下界 <i>b</i><sub><i>K</i>+1</sub> ≤ <i>R</i>(<i>F</i><sub><i>K</i></sub>) 或 <i>K</i> ≥ 2 时的逐层等式 <i>R</i>(<i>F</i><sub><i>K</i></sub>) = <i>b</i><sub><i>K</i>+1</sub>。

## 从第 8 子项到原生下降路径

1. **取出阶梯。** <i>K</i> ≥ 1 时，[`Tiles.raw`](Proof/R5TriStartTiles.lean#L130) 将 <i>F</i><sub><i>K</i></sub>&#91;8&#93; 分解成根部和八个块。[删去最后 <i>K</i> 行](Proof/R5TriStartBase.lean#L88)后留下末块的阶梯。删去的是一条三点行和 <i>K</i> − 1 条同父行，<i>K</i> = 1 时只删一行。
2. **生成 23 列。** 在所得图 <i>Z</i> 上取 <i>Z</i>&#91;22&#93;，按 [`expand_op`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Scan.lean#L28) 即 `expand Z 21`。保留头两列，再从 21 个复制块各取一列，列号从 0 到 22。[`grow`](Proof/R5TriStart.lean#L76) 截到列 22 的第 14 号槽。[`full`](Proof/R5TriSeedFull.lean#L103) 读出完整初帧 <i>X</i>。每列的[五片叶](Proof/R5TriSeedShape.lean#L10)依次是 1,ω<sup><i>K</i></sup>,ω<sup><i>K</i></sup>⋅2,ω<sup><i>K</i></sup>⋅3,ω<sup><i>K</i></sup>⋅4，末边界和星标各占一对额外位置。
3. **实现任意一次 `Down`。** 先按[有限操作表](Proof/R5TriTargetRound.lean#L41)计数。若共 <i>i</i> 笔，在末列装入 <i>i</i> + 2 个尾点。一次[水平插入](Proof/R5TriPush.lean)消耗一个尾点，整次对齐 `Forward` 和拼接由[同一次纵切](Proof/R5TriPaste.lean)完成，也消耗一个尾点。两种动作均给出 `IBLP.Path`，[`cuts` 与 `actions`](Proof/R5TriFinal.lean#L10) 已证明所需条件。最后至少舍去一列，[截回完整图](Proof/R5TriTargetPhysical.lean#L51)时秩严格下降。
4. **保留严格号。** [对原图秩归纳](Proof/R5TriTargetRank.lean#L16)得到 `Down` 可及，树秩至多为 <i>R</i>(<i>X</i>)。上游 `measure` 因而给出 μ(<i>K</i>,1) ≤ <i>R</i>(<i>X</i>) + 1。[`two_steps`](Proof/R5TriTargetStrict.lean#L23) 核实从 <i>F</i><sub><i>K</i></sub>&#91;8&#93; 到 <i>Z</i>、从 <i>Z</i> 到 <i>X</i> 各有一段非空下降，故 <i>R</i>(<i>X</i>) + 1 ≤ <i>R</i>(<i>Z</i>) &lt; <i>R</i>(<i>F</i><sub><i>K</i></sub>&#91;8&#93;)。

## 普通侧各层的实际地址

仍记普通侧端点为 <i>P</i> = 3211。父列从 1 编号，令 <i>H</i><sub><i>k</i></sub> 表示连续 <i>k</i> 列 `(2,2)`。<i>L</i><sub><i>k</i></sub> 写作 (0)(1<sup><i>H</i><sub><i>k</i></sub>(2)</sup>)，<i>A</i><sub><i>k</i>,<i>m</i></sub> 的首列为空，第二列并排 <i>m</i> 个 1<sup><i>H</i><sub><i>k</i></sub></sup>。对每个 <i>k</i> ≥ 0，[`generated` 与 `first`](Proof/R5TriProbePath.lean#L77-L92) 从 `seed 3` 逐步核对以下地址。0<sup><i>j</i></sup> 表示连续 <i>j</i> 个下标 0，<i>k</i> 占一个下标。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/triad-05-dark.svg">
    <img alt="[2,1,1,k,1] 0^k [1] 0^(k+1) ⟶ L_k, L_k[n] = A_(k,n+1)." src="equations/triad-05-light.svg">
  </picture>
</p>

把种子号 3 写在最前面，<i>L</i><sub>0</sub>,<i>L</i><sub>1</sub>,<i>L</i><sub>2</sub> 依次为 `32110110`、`3211110100`、`321121001000`。对每个 <i>k</i> ≥ 0，[`return_step` 与 `bounds`](Proof/R5TriProbeRank.lean#L20-L58) 给出

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/triad-06-dark.svg">
    <img alt="L_(k+1)[0] = P[k], ρ_B(L_k) &lt; ρ_B(P[k]) &lt; ρ_B(L_(k+1))." src="equations/triad-06-light.svg">
  </picture>
</p>

[<i>L</i><sub><i>k</i></sub> 在 <i>P</i> 以下严格递增且共尾](Proof/R5TriProbeRank.lean#L60-L76)，其秩的上确界是 <i>W</i>。固定 <i>k</i> 后，[各个 <i>A</i><sub><i>k</i>,<i>n</i>+1</sub> 在 <i>L</i><sub><i>k</i></sub> 以下严格递增且共尾](Proof/R5TriProbeRank.lean#L78-L111)。这些都是普通侧的结论。

## 同下标的跨系统严格比较

令 <i>s</i><sub><i>k</i>+1</sub> = (1,<i>k</i> + 3)，<i>b</i><sub><i>k</i>+1</sub> = ρ<sub>ω</sub>(<i>s</i><sub><i>k</i>+1</sub>)。对所有自然数 <i>k</i>,<i>n</i>，[`all_children`](Proof/R5HighLow.lean#L15) 与 [`all_seeds`](Proof/R5HighLow.lean#L24) 给出

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/triad-07-dark.svg">
    <img alt="ρ_ω(s_(k+1)[n]) &lt; ρ_B(L_k[n]), b_(k+1) ≤ ρ_B(L_k) &lt; ρ_B(P[k])." src="equations/triad-07-light.svg">
  </picture>
</p>

- <i>k</i> &gt; 0 时，先用[逐列系数界](Proof/R5HighLowGeometry.lean)确定边的编码长度，再在[实际初图](Proof/R5HighStart.lean)中找到所需的头。[逐块模拟](Proof/R5HighLowDynamics.lean)保证弱侧的每个后继都能被普通侧的严格下降覆盖。
- <i>k</i> = 0 时，[裸头复制](Proof/R5HighLowBareCopy.lean)和[父链保持](Proof/R5HighLowBareDynamics.lean)给出[单独的模拟](Proof/R5HighLowZero.lean)，包含 <i>n</i> = 0。

逐项比较是严格的。取上确界后得到非严格界，因而还允许对应的种子等秩。这个证明直接使用无提取弱岩浆规则。

**辅助结果的条件。** HZY 的[有限整数点与极限](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/y_btbms/integers.zh.md)讨论了 <i>L</i><sub>1</sub> 与带提升 1-Y 的关系。[`R5TriAnchor`](Proof/R5TriAnchor.lean#L21-L48) 核对 `anchor` 即 <i>L</i><sub>1</sub>、`jump`、`peak` 的普通生成路径及 `peak[n] = ladder n`。同文件的 [`jump_limit`](Proof/R5TriAnchor.lean#L70) 证明，若 <i>a</i> = ω<sup><i>a</i></sup>、<i>z</i><sub>0</sub> = <i>a</i> 且 <i>z</i><sub><i>n</i>+1</sub> = <i>a</i>⋅ω<sup><i>z</i><sub><i>n</i></sub></sup>，则 sup<sub><i>n</i></sub><i>z</i><sub><i>n</i></sub> 是严格大于 <i>a</i> 的最小 ε 数。把此结论用于具体森林还需要验证秩的递推式。

在 <i>L</i><sub>1</sub> 以下的良序中，[`lower` 与 `upper`](Proof/R5TriAnchorTransfer.lean#L32-L85) 分别给出两条条件推论。

- 若无界多个带提升 1-Y 种子各能与某个 <i>L</i><sub>1</sub> 以下的标准式配对，且各自的配对关系 `Covers` 能把每次展开送到更小的普通标准式并保持配对，则 <i>b</i><sub>2</sub> ≤ ρ<sub>B</sub>(<i>L</i><sub>1</sub>)。
- 若无界多个 <i>n</i> 满足 `Present n`，即 <i>L</i><sub>1</sub>&#91;<i>n</i>&#93; 的严格初段可序嵌入某个由 `Bare.plus k` 证明良序的呈示，其中 <i>k</i> &gt; 0，则 ρ<sub>B</sub>(<i>L</i><sub>1</sub>) ≤ <i>b</i><sub>2</sub>。

[弱侧样例](Proof/R5TriAnchorSamples.lean)只作有限复算。上述两个前提尚未在此证明。三域同构保证等秩点存在，本仓库尚未形式化 <i>L</i><sub><i>k</i></sub> 与指定弱种子 (1,<i>k</i> + 3) 的逐层等秩关系。

## 普通侧的七个点

仍记 <i>F</i> = 3211，父号按通常写法从一开始。令

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/triad-08-dark.svg">
    <img alt="L = L_1, J = L(1,1), D = J(3,3,3), T = J(3^((4)))." src="equations/triad-08-light.svg">
  </picture>
</p>

[`strict` 和 `narrow`](Proof/R5PointAnchorFinal.lean#L50-L76) 给出普通标准域中的位置

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/triad-09-dark.svg">
    <img alt="F[0] &lt; L &lt; J &lt; J(3) &lt; J(3,1) &lt; J(3,3) &lt; D &lt; T &lt; F[1] &lt; L_2." src="equations/triad-09-light.svg">
  </picture>
</p>

这里 <i>R</i> 表示普通侧严格初段的序型。由 [`term_zero` 与 `term_rank`](Proof/R5PointAnchor.lean#L59-L90) 以及 [`seed_fixed` 与 `J_rank`](Proof/R5PointAnchorSeed.lean#L101-L107)，有

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/triad-10-dark.svg">
    <img alt="J[0] = L, R(J[n + 1]) = R(L)⋅ω^(R(J[n])), R(J) = ε^+(R(L))." src="equations/triad-10-light.svg">
  </picture>
</p>

ε<sup>+</sup>(α) 是严格大于 α 的最小 ε 数。另有 <i>D</i> = <i>T</i>&#91;2&#93;，并且 [`peak_cofinal`](Proof/R5PointAnchorFinal.lean) 用一条对角列给出 <i>R</i>(<i>T</i>) = sup<sub><i>n</i></sub><i>R</i>(<i>T</i>&#91;<i>n</i> + 2&#93;&#91;<i>n</i>&#93;)。

## 弱侧的六组展开

令 <i>A</i> = (1,4,2,6,4)，<i>X</i><sub><i>t</i></sub> = <i>A</i> ⌢ (<i>t</i>)。串的拼接记为  ⌢ 。下表中的每行在固定前缀后，依次拼接所有指定的块。<i>n</i> 可为零，空范围不添任何项。

| 展开 | 固定前缀 | 依次拼接的块 | 证明 |
| --- | --- | --- | --- |
| <i>A</i>&#91;<i>n</i>&#93; | (1,4) | (2 + <i>i</i>,6 + <i>i</i>)，0 ≤ <i>i</i> ≤ <i>n</i> | [`a4_children`](Proof/R5PointWeakCopy.lean#L275) |
| <i>X</i><sub>5</sub>&#91;<i>n</i>&#93; | <i>A</i> | (4)，重复 <i>n</i> 次 | [`expand5`](Proof/R5PointWeakLine.lean#L238) |
| <i>X</i><sub>6</sub>&#91;<i>n</i>&#93; | <i>A</i> | (5 + 3<i>i</i>,9 + 3<i>i</i>,7 + 3<i>i</i>)，0 ≤ <i>i</i> &lt; <i>n</i> | [`expand6`](Proof/R5PointWeakTriple.lean#L164) |
| <i>X</i><sub>7</sub>&#91;<i>n</i>&#93; | <i>A</i> | (6 + 2<i>i</i>)，0 ≤ <i>i</i> &lt; <i>n</i> | [`expand7`](Proof/R5PointWeakLine.lean#L243) |
| <i>X</i><sub>8</sub>&#91;<i>n</i>&#93; | <i>A</i> | (<i>p</i><sub><i>i</i></sub>)，0 ≤ <i>i</i> &lt; <i>n</i> | [`expand8`](Proof/R5PointWeakLine.lean#L246) |
| <i>X</i><sub>9</sub>&#91;<i>n</i>&#93; | <i>A</i> | (8⋅2<sup><i>i</i></sup>)，0 ≤ <i>i</i> &lt; <i>n</i> | [`expand9`](Proof/R5PointWeakNine.lean) |

其中 <i>p</i><sub>0</sub> = 7，<i>p</i><sub><i>i</i>+1</sub> = <i>p</i><sub><i>i</i></sub> + 4 + <i>i</i>。[实际路径](Proof/R5PointWeak.lean#L105-L157)还给出 (1,4,3)&#91;2&#93; = <i>X</i><sub>10</sub>，以及从 <i>A</i> 到 <i>X</i><sub>5</sub>,…,<i>X</i><sub>10</sub> 的严格秩链。[基本列共尾性](Proof/R5PointWeakSteps.lean)适用于 <i>A</i> 及这六个延长串。

以上计算尚未给出 <i>A</i> 和 <i>J</i> 等秩的跨系统证明。
