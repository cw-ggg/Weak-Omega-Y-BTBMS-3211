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

[HZY 论文](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/ard/IBLP.md)式（1）取任意 <i>r</i> ≥ 0，每列 2<i>r</i> + 5 叶，从 <i>F</i><sub><i>K</i></sub>&#91;2<i>r</i> + 8&#93; 启动。这里构造了 <i>r</i> = 0 的启动。一般情形的 [`Start.strict`](Proof/R5TriTargetRank.lean#L56) 和 [`Start.interval`](Proof/R5TriTargetLimit.lean#L42) 仍要求相应的启动与下降证明。本仓库未据此证明一般的逐层下界 <i>b</i><sub><i>K</i>+1</sub> ≤ <i>R</i>(<i>F</i><sub><i>K</i></sub>) 或 <i>K</i> ≥ 2 时的逐层等式 <i>R</i>(<i>F</i><sub><i>K</i></sub>) = <i>b</i><sub><i>K</i>+1</sub>。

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

取上确界时，逐项严格比较给出种子秩的非严格界。下节用另一个方向的逐项比较证明等号。

## 高位种子的等秩与互译

取 <i>k</i> ≥ 1，<i>n</i> ≥ 0。仍用 <i>P</i> 表示普通端点 `3211`。记 <i>s</i> = (1,<i>k</i> + 3)。源码中的 <i>K</i> 为 <i>k</i> − 1，[`lower`](Proof/R5HighLow.lean#L10-L13) 和 [`upper`](Proof/R5HighIntegrate.lean#L48-L54) 给出

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/triad-12-dark.svg">
    <img alt="ρ_ω(s[n]) &lt; ρ_B(L_k[n]) &lt; ρ_ω(s[2n + 60])." src="equations/triad-12-light.svg">
  </picture>
</p>

两侧基本列各自共尾，因此两条不等式分别给出两个方向的非严格界。合并后得到种子等秩。再由普通侧的相邻项比较，[`seed`](Proof/R5HighIntegrate.lean#L57-L63) 给出

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/triad-13-dark.svg">
    <img alt="ρ_B(P[k−1]) &lt; ρ_ω(s) = ρ_B(L_k) &lt; ρ_B(P[k])." src="equations/triad-13-light.svg">
  </picture>
</p>

同一定理给出实际生成地址和两个严格初段的序同构。特别地，<i>k</i> = 1 时，<i>L</i><sub>1</sub> 的秩等于弱种子 (1,4) 的秩。由 [`E_type`](Proof/R5PointWeak.lean#L16) 还可把这个秩写成带提升 1-Y 的 `OneY.Numeric.GeneratedLt` 的序型。以下命令直接核对两个定理的组合。

```lean
import R5HighIntegrateTranslate
import R5PointWeak

#check (R5HighIntegrate.seed 0).2.1
  |>.trans R5PointWeak.E_type
```

### 反向逐项比较的证明

1. 固定 <i>K</i>,<i>n</i> 后，先构造[有限表的程序](Proof/R5HighIntegrate.lean#L19-L20)。若反向严格界失败，[`uncontinued`](Proof/R5HighUpEnd.lean#L14) 导出一处不能延续的选择。[`fromCuts`](Proof/R5HighLettersActual.lean#L106) 把它转到同一个规范入口，并保证字母编号覆盖所需的值。因而只需证明这种选择总能延续。
2. 在第一处切分上直接计算选择结果。[`back` 与 `rows`](Proof/R5HighIntegrateFirst.lean#L59-L70) 把选中的记录带回首处，并逐条核对相应的表行。[`priority`](Proof/R5HighIntegratePriority.lean#L81) 在每个已有集合的平方上构造优先级比较的图。[`paid`](Proof/R5HighIntegratePaid.lean#L28) 由此核实每一段所需的费用。
3. 对同一张表，[`reads`](Proof/R5HighIntegrateReads.lean#L27) 核实实际读出的字母、编号和首个差异。[`continues`](Proof/R5HighIntegrate.lean#L30-L44) 将这些结果合起来，补全读取位置，得到所需的延续。这与第一步矛盾，故反向严格界成立。

### 程序的成功条件

[`toOrdinary`](Proof/R5HighIntegrateTranslate.lean#L13-L15) 从输入词读出 <i>k</i>，构造 <i>L</i><sub><i>k</i></sub>。[`toWeak`](Proof/R5HighIntegrateTranslate.lean#L18-L24) 用内层列数求出候选下标，核对整棵森林后再返回弱词。对任意输入词 <i>x</i> 和森林 <i>y</i>，以下三条由 [`ordinary_iff`](Proof/R5HighIntegrateTranslate.lean#L36) 与 [`inverse`](Proof/R5HighIntegrateTranslate.lean#L46) 证明等价。

- `toOrdinary x = some y`。
- `toWeak y = some x`。
- 存在 <i>k</i> ≥ 1，使 <i>x</i> = (1,<i>k</i> + 3) 且 <i>y</i> = <i>L</i><sub><i>k</i></sub>。

对任意从弱侧全域到普通 `3211` 严格初段的序同构，[`translated`](Proof/R5HighIntegrateTranslate.lean#L93-L101) 证明程序成功时恰好读出该同构的值。[`between`](Proof/R5HighIntegrateTranslate.lean#L82) 还把 <i>L</i><sub><i>k</i></sub>&#91;<i>n</i>&#93; 的逆像严格夹在 <i>s</i>&#91;<i>n</i>&#93; 与 <i>s</i>&#91;2<i>n</i> + 60&#93; 之间。

[`equality`](Proof/R5HighIntegrateTranslate.lean#L57-L63) 用高位种子与端点基本列的共尾性再次推出两域等序型。[`endpoint`](Proof/R5HighIntegrateTranslate.lean#L103) 给出同时满足全部这些条件的同一个序同构。这个存在性证明使用经典选择。上述两个可执行函数的定义域限于种子族与对应的森林族。

### 其他比较引理

**辅助结果的条件。** HZY 的[有限整数点与极限](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/y_btbms/integers.zh.md)讨论了 <i>L</i><sub>1</sub> 与带提升 1-Y 的关系。[`R5TriAnchor`](Proof/R5TriAnchor.lean#L21-L48) 核对 `anchor` 即 <i>L</i><sub>1</sub>、`jump`、`peak` 的普通生成路径及 `peak[n] = ladder n`。同文件的 [`jump_limit`](Proof/R5TriAnchor.lean#L70) 证明，若 <i>a</i> = ω<sup><i>a</i></sup>、<i>z</i><sub>0</sub> = <i>a</i> 且 <i>z</i><sub><i>n</i>+1</sub> = <i>a</i>⋅ω<sup><i>z</i><sub><i>n</i></sub></sup>，则 sup<sub><i>n</i></sub><i>z</i><sub><i>n</i></sub> 是严格大于 <i>a</i> 的最小 ε 数。把此结论用于具体森林还需要验证秩的递推式。

在 <i>L</i><sub>1</sub> 以下的良序中，[`lower` 与 `upper`](Proof/R5TriAnchorTransfer.lean#L32-L85) 分别给出两条条件推论。

- 若无界多个带提升 1-Y 种子各能与某个 <i>L</i><sub>1</sub> 以下的标准式配对，且各自的配对关系 `Covers` 能把每次展开送到更小的普通标准式并保持配对，则 <i>b</i><sub>2</sub> ≤ ρ<sub>B</sub>(<i>L</i><sub>1</sub>)。
- 若无界多个 <i>n</i> 满足 `Present n`，即 <i>L</i><sub>1</sub>&#91;<i>n</i>&#93; 的严格初段可序嵌入某个由 `Bare.plus k` 证明良序的呈示，其中 <i>k</i> &gt; 0，则 ρ<sub>B</sub>(<i>L</i><sub>1</sub>) ≤ <i>b</i><sub>2</sub>。

[弱侧样例](Proof/R5TriAnchorSamples.lean)仅核算有限个例子。上面的高位等秩定理直接比较两条基本列，无须使用这两条条件推论。

## 种子之后的等秩对应

取 <i>k</i> ≥ 1。令 <i>V</i> = (1,<i>k</i> + 3,2,<i>k</i> + 5)，<i>L</i> = <i>L</i><sub><i>k</i></sub>。下文的下标 <i>m</i>、<i>n</i> 均从 0 开始。用 <i>U</i><sub><i>m</i></sub> 表示在 <i>V</i> 后写 <i>m</i> + 1 个 4，用 <i>J</i><sub><i>m</i></sub> 表示在 <i>L</i> 后写同样多列 `(1,1)`。其中每列的父号都从 1 编号。用 <i>X</i> 和 <i>M</i> 分别表示在 <i>U</i><sub>0</sub> 后添 5 和在 <i>J</i><sub>0</sub> 后添一列 `(3)` 所得的点。

从种子的秩开始，反复取严格大于当前值的最小 ε 数，得到序列 α<sub>0</sub>、α<sub>1</sub>、…。用 ε<sup>+</sup> 表示这个运算。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/series-rank-dark.svg">
    <img alt="α₀ = ρ_ω(1,k+3) = ρ_B(L)，αₘ₊₁ = ε⁺(αₘ) = ρ_ω(Uₘ) = ρ_B(Jₘ)，ρ_ω(X) = ρ_B(M) = supₘ αₘ₊₁。" src="equations/series-rank-light.svg">
  </picture>
</p>

证明还给出 <i>X</i>&#91;<i>m</i>&#93; = <i>U</i><sub><i>m</i></sub> 及 <i>M</i>&#91;<i>m</i>&#93; = <i>J</i><sub><i>m</i></sub>。见[弱词的值](Proof/R5SeriesFive.lean#L116)、[普通森林的各列](Proof/R5SeriesOrd.lean#L59-L81)、[迭代公式](Proof/R5SeriesIterate.lean#L67-L101)和[两侧的等秩定理](Proof/R5SeriesRise.lean#L18-L39)。在 `m_row K m`、`m_value K` 中取 `K = k − 1`。当 <i>k</i> = 1 时，[`J4`](Proof/R5SeriesMatch.lean#L46) 把弱词 (1,4,2,6,4) 与下节的普通点 <i>J</i> 对应起来。

### 基本列的下标

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/series-shift-dark.svg">
    <img alt="U₀[n] ↔ J₀[n+1]，Uₘ[n+1] ↔ Jₘ[n+2]。" src="equations/series-shift-light.svg">
  </picture>
</p>

双向箭头表示等秩。两行分别由 [`J_shift`](Proof/R5SeriesMatch.lean#L42-L44) 与 [`interior`](Proof/R5SeriesRise.lean#L72) 给出。其余小下标可以直接读出。

- <i>J</i><sub>0</sub>&#91;0&#93; 是 <i>L</i>，对应弱种子。<i>U</i><sub>0</sub>&#91;0&#93; 是 <i>V</i>，对应 <i>J</i><sub>0</sub>&#91;1&#93;。
- <i>m</i> ≥ 1 时，两边取下标 0 都删掉最后一个 4 或最后一列 `(1,1)`，回到前一对。普通侧见 [`double_zero`](Proof/R5PointAnchorDouble.lean#L70) 和 [`M_succ`](Proof/R5SeriesOrd.lean#L80)。
- <i>m</i> ≥ 1 时，为求 <i>J</i><sub><i>m</i></sub>&#91;1&#93; 的弱侧原像，把 <i>U</i><sub><i>m</i></sub> 的最后一个 4 改成 3，再取下标 1。这个中间词由[实际下降路径](Proof/R5SeriesThree.lean#L23-L34)生成，[`bridge`](Proof/R5SeriesThree.lean#L84) 证明结果等秩。

例如 <i>k</i> = 1 时，<i>J</i><sub>1</sub> 的前三个子项分别对应 (1,4,2,6,4)、(1,4,2,6,4,2,6,4)、(1,4,2,6,4,3,7,5)。

这给出两个方向的完整覆盖。以末添 5 的 <i>X</i> 和普通点 <i>M</i> 为起点，[`top` 与 `first_generation`](Proof/R5SeriesAll.lean#L19-L21) 处理起点和全部子项，[`second_Y` 与 `second_B`](Proof/R5SeriesAll.lean#L31-L55) 分别处理两侧任意再展开一次所得的项。第二代单独列出两种方向，是因为普通侧有些下标的逆像并不沿用弱侧相同的两步地址。

### 末项为二的对应

仍取 <i>k</i> ≥ 1，令 <i>S</i> = (1,<i>k</i> + 3,2)，<i>T</i> = <i>L</i><sub><i>k</i></sub>(1)。记 α<sub>0</sub> 为弱种子 (1,<i>k</i> + 3) 的秩。这时两个基本列的下标完全一致。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/series-single-dark.svg">
    <img alt="ρ_ω(S) = ρ_B(T) = α₀·ω，ρ_ω(S[n]) = ρ_B(T[n]) = α₀·(n+1)。" src="equations/series-single-light.svg">
  </picture>
</p>

[`W_val` 与 `B_code`](Proof/R5SeriesSingle.lean#L20-L42) 确定两个标准式，[`rank` 和 `children`](Proof/R5SeriesSingle.lean#L47-L59) 给出秩等式。[`Single.pair`](Proof/R5SeriesSingleRun.lean#L95-L100) 在原始输入上同时给出互译结果和等秩证明。取下标 0 得到种子对应。

### 末添 6 与混合列

仍取 <i>k</i> ≥ 1。令 <i>Y</i> 为 (1,<i>k</i> + 3,2,<i>k</i> + 5,4,6)，<i>N</i> 为 <i>J</i><sub>0</sub> 后添一列 `(3,1)` 所得的普通点。父号从 1 开始，程序中这一列的两项分别引用编号 2 和 0。由 [`six_children` 和 `six_eq`](Proof/R5SeriesSixMatch.lean#L110-L128)，**<i>Y</i> 与 <i>N</i> 等秩，且对每个 <i>n</i> ≥ 0，两侧第 <i>n</i> 个子项等秩。** 这两个定理的参数 `K` 取 <i>k</i> − 1。

当 <i>k</i> = 1 时，<i>N</i> 就是下节七个普通点中的 <i>J</i>(3,1)。第零项回到 (1,4,2,6,4) 与 <i>J</i>。下标为 2 时，<i>N</i> 的子项译成 (1,4,2,6,4,5,9,7,8,12,10)。

这里用到一个能处理两侧宽度不同的[代换定理](Proof/R5SeriesAttach.lean#L48-L51)。[祖先表条件](Proof/R5SeriesGate.lean#L13-L20)指定一个切口，并限制后段向前连接的列。在满足这些条件、前段已对应同一 ε 数、普通拼接得到标准式时，可用与后段局部秩相同的普通点完成拼接。证明给出拼接后的等秩关系和新的 ε 数不动点等式。

对 <i>Y</i> 的每个子项，[`sixGate`](Proof/R5SeriesSixMatch.lean#L42) 验证切口条件。普通侧的[第零项](Proof/R5SeriesSixOrd.lean#L67)为 <i>J</i><sub>0</sub>，后继下标满足[拼接递推](Proof/R5SeriesSixOrd.lean#L91)。按下标归纳做[局部代换](Proof/R5SeriesSixMatch.lean#L78-L93)，再还原完整秩。最后对两边的基本列分别取上确界，得到母项等秩。

### 末添 7 和 8 的逐项对应

令 <i>A</i> = (1,<i>k</i> + 3,2,<i>k</i> + 5,4)，仍取 <i>k</i> ≥ 1，<i>J</i><sub>0</sub> = <i>L</i><sub><i>k</i></sub>(1,1)。在下表的每一行中，两个母项等秩，且对**所有** <i>n</i> ≥ 0，二者第 <i>n</i> 个基本列项也等秩。

| 弱词 | 普通森林 | 证明 |
|---|---|---|
| <i>A</i> ⌢ (7) | <i>J</i><sub>0</sub>(3,3) | [`seven_children` 与 `seven_eq`](Proof/R5SeriesSeven.lean#L99-L104) |
| <i>A</i> ⌢ (8) | <i>J</i><sub>0</sub>(3,3,3) | [`eight_children` 与 `eight_eq`](Proof/R5SeriesEight.lean#L85-L90) |

右列括号内的所有 3 都在同一列。两行的第零项都是 <i>A</i> 与 <i>J</i><sub>0</sub>。当 <i>k</i> = 1、<i>n</i> = 2 时，两个普通子项依次译为 (1,4,2,6,4,6,8) 和 (1,4,2,6,4,7,11)。

证明记录弱侧祖先表中可供后续列连接的位置，以及它们在普通森林中对应的列。遇到只有一个出口的整段，可以保留它的出口和局部秩。末添 7 时，[`seven_trace`](Proof/R5SeriesSeven.lean#L72) 逐列延长记录，[`Layer.solve`](Proof/R5SeriesLayerSolve.lean#L83) 对局部秩作良基归纳，证明两侧相等。末添 8 时，新列两行的父边可分别落在此前的不同位置。[`eight_trace`](Proof/R5SeriesEight.lean#L58) 同时记录两行的连接，[`Grid.solve`](Proof/R5SeriesGridSolve.lean#L163) 证明相应的等秩结论。最后[还原每个子项的秩并取上确界](Proof/R5SeriesLadder.lean#L52-L70)，得到两条母项等式。

### 末添 9 的母项与基本列

仍设 <i>k</i> ≥ 1，令 <i>X</i> = <i>A</i> ⌢ (9)。在 <i>J</i><sub>0</sub> 后面添一列，列内只有一个父号 3，附带的森林是单列 `(4)`。记所得普通点为 <i>T</i><sub><i>k</i></sub> = <i>J</i><sub>0</sub>(3<sup>(4)</sup>)。下表每行给出一对等秩点。证明见[母项与弱侧基本列](Proof/R5SeriesNine.lean#L63-L85)和[两侧第一代](Proof/R5SeriesNineRun.lean#L47-L53)。方括号表示基本列下标，从 0 开始。

| 弱词 | 普通森林 |
|---|---|
| <i>X</i> | <i>T</i><sub><i>k</i></sub> |
| <i>X</i>&#91;0&#93; = <i>A</i> | <i>J</i><sub>0</sub> |
| <i>A</i> ⌢ (5) | <i>T</i><sub><i>k</i></sub>&#91;0&#93; |
| <i>A</i> ⌢ (7) | <i>T</i><sub><i>k</i></sub>&#91;1&#93; |
| <i>X</i>&#91;<i>n</i> + 1&#93; | <i>T</i><sub><i>k</i></sub>&#91;<i>n</i> + 2&#93;，<i>n</i> ≥ 0 |

普通侧第 <i>t</i> 项恰好是在 <i>J</i><sub>0</sub> 后添一列，列内有 <i>t</i> + 1 个不带附加森林的父号 3。因此表格同时给出了任意正数个 3 组成的单列的弱侧原像。特别地，普通侧下标 2 对应 <i>A</i> ⌢ (8)。当 <i>k</i> = 1 时，<i>T</i><sub>1</sub> 是[普通七点中的最后一点](Proof/R5SeriesNineRun.lean#L16-L24)。

在弱词的[祖先表](Proof/R5SeriesStairs.lean)中，新增各列所需的行数逐列增加。对第 <i>n</i> + 1 个子项，最后一列有 <i>n</i> + 3 条指定的行连接。[`Rows.solve`](Proof/R5SeriesRowsSolve.lean#L119) 给出单向的秩比较。[`lower`](Proof/R5SeriesRowsBound.lean#L22) 先将普通侧的起始列放到弱侧相应位置，反向比较则将弱侧末列的各次展开送入普通点的子项，得到 [`stair_rank`](Proof/R5SeriesRowsBound.lean#L71)。恢复完整秩后，两条错开一个下标的尾列逐项等秩。它们分别在各自母项下共尾，所以母项也等秩。

### 从末添 8 开始的有限路径

固定 <i>k</i> ≥ 1。以弱词 <i>A</i> = (1,<i>k</i> + 3,2,<i>k</i> + 5,4) 和普通森林 <i>J</i> = <i>L</i><sub><i>k</i></sub>(1,1) 为起始前缀。给 <i>A</i> 添 8，在 <i>J</i> 后添一列 `(3,3,3)`。两边取任意相同下标的子项作为第一对。以下用从 0 开始的列号和父号描述程序，因此父号 0 在正文的一基记法中写作 1。

[关系 `Reach`](Proof/R5SeriesFigurePath.lean#L8-L13) 允许交替做下列两种操作，次数为任意有限数。

- 截取普通森林的前 <i>i</i> 列，同时截取弱词的前 <i>i</i> + 2 个数，其中 <i>i</i> ≥ 3。
- 若普通森林比 <i>J</i> 宽，且末列第二个父号为正，就在两侧取同一任意下标的子项。

从列号 2 开始，每一列都含两个不带附加森林的父号。[祖先表的对应](Proof/R5SeriesFigure.lean#L15-L27)在截取和[同步复制](Proof/R5SeriesFigureCopy.lean)下保持，给出两侧的等秩关系。每个层号都有[任意长的实例](Proof/R5TranslatorDirect.lean#L44-L52)。从下标 <i>n</i> + 1 的第一对出发，接着连续取 <i>n</i> + 1 次下标 2，每一步普通森林都严格增宽。

**再取一代。** 对 `Reach` 中的每一对，程序还处理双方各自的所有子项。当普通侧仍比 <i>J</i> 宽时，包括第二父号为 0 的情形在内，两侧下标相同。若已经截到 <i>J</i>，弱侧也恰好回到 <i>A</i>。此时普通第 0 项对应弱种子，普通第 <i>m</i> + 1 项对应弱第 <i>m</i> 项。见[弱侧取项](Proof/R5TranslatorOrbit.lean#L80-L87)和[普通侧取项](Proof/R5TranslatorOrbit.lean#L94-L107)。

因而两侧[全部第二代](Proof/R5TranslatorOrbit.lean#L126-L129)都能互译。若第一次取正下标 <i>n</i> + 1，第二次取 <i>m</i>，则此时普通侧宽 3 + <i>n</i> + <i>m</i>，还可任取[第三代](Proof/R5TranslatorOrbit.lean#L131-L143)。只有 <i>n</i> = <i>m</i> = 0 时，第三步用到 <i>J</i> 处的下标调整。

**从父号直接算数字。** [列号至少为 3 时，第一父号](Proof/R5SeriesFigurePrevious.lean#L52)指向前一列。对列号 <i>i</i> ≥ 3，记第二父号为 <i>p</i>。从 <i>p</i> 出发沿第二父号向前走，直到 0 为止，记步数为 <i>h</i>。从 0 出发所需步数为 0。[差分公式](Proof/R5SeriesFigureDifference.lean#L42-L43)说弱词在位置 <i>i</i> + 2 的数等于前一个数加 <i>h</i> + 2。因此，知道层号和普通森林，就能[从前五个数逐列恢复弱词](Proof/R5SeriesFigureDecode.lean#L9-L16)。

反向时，[扫描程序](Proof/R5SeriesFigureDirect.lean#L12-L26)从目标宽度 <i>N</i> 的第一对开始。当弱词前缀吻合时就前进一列。否则在首次不合处降第二父号，并用普通展开补足宽度。[路径重排](Proof/R5SeriesFigurePath.lean#L123-L170)保证任意合法交错路径都能化成这种次序。一次扫描最多走 (<i>N</i> − 3)(<i>N</i> + 1) + <i>N</i> 步，见[步数界与完备性](Proof/R5SeriesFigureScan.lean)。该界只计扫描步数，单步还需展开或比较前缀。

若第二父号为 0，设母项普通宽度为 <i>j</i> + 1，弱词为 <i>s</i>。第 <i>n</i> 项宽度为 (<i>n</i> + 1)<i>j</i>。[第 0 项](Proof/R5SeriesFigureEdge.lean#L15)删去末列。已知第 <i>n</i> 项的弱词后，去掉它的前两个数，把余下各数都加上 <i>s</i> 的末数再减 3，接在 <i>s</i> 去掉末数的前缀后，就得到[第 <i>n</i> + 1 项](Proof/R5SeriesFigureAffine.lean)。程序对目标宽度的[有限个因数](Proof/R5SeriesFigureSearch.lean#L19-L38)恢复候选母项，再按此公式核对整个输出。

### 任意有限次嵌套

对任意固定层号 <i>K</i> = <i>k</i> − 1，先取上述 `Reach` 中的对应对。然后反复用下面的规则扩大范围，得到[归纳定义的 `Inside K`](Proof/R5SeriesFigureNest.lean#L14-L17)。

1. 外层母项 <i>p</i> 在 `Reach` 内。它的普通侧有 <i>j</i> + 1 列，<i>j</i> ≥ 3，最后一列的两个父号依次为 <i>j</i> − 1 和 0。见 [`Last`](Proof/R5SeriesFigureJoin.lean#L14-L18)。
2. 内层 <i>q</i> 是已经得到的同层对应对，且其普通森林严格小于 <i>p</i> 的普通森林。
3. 对弱词，删去外层末数 <i>c</i>，再把内层去掉前两个数字后剩下的各数加上 <i>c</i> − 3，接到外层之后。普通侧在相应位置[接入内层森林](Proof/R5SeriesFigureMount.lean)。[`plug`](Proof/R5SeriesFigureInject.lean#L15-L17) 合并两侧操作。

[代换定理](Proof/R5SeriesFigureInject.lean)先在带有层号和局部秩条件的配对 `Matched` 上证明这一步保持配对，且所得普通点仍严格低于外层母项。[`Inside.matched` 与 `Inside.rank`](Proof/R5SeriesFigureNest.lean#L19-L24) 据此给出两侧生成性和实际秩等式。外层可以反复使用，也可以逐层更换。

[识别器](Proof/R5SeriesFigureReader.lean)只需要一个弱词或一个普通森林。先尝试直接识别 `Reach`，再枚举可能的切口，恢复母项并递归识别内部，核对层号、严格次序和重新拼接的结果。每个有效切口都使内部输入缩短 <i>j</i>。以原输入的长度或列数为深度上界，[程序恰好识别整个嵌套域](Proof/R5SeriesFigureParse.lean)。

[`extended`](Proof/R5TranslatorNested.lean#L14-L25) 合并此程序与 `peaks`。在 `Inside` 内，[原程序 `direct` 能处理的点](Proof/R5TranslatorOutside.lean)恰为原有限路径及第二父号归零后的一代。因而可以[精确刻画两个方向同时新增的点](Proof/R5TranslatorNested.lean#L38-L51)。对任意自然数 <i>K</i>、<i>m</i>、<i>n</i>，[`sample K m n`](Proof/R5SeriesFigureInfinite.lean#L32-L38) 都是新增点，其普通森林有 (<i>n</i> + 1)(<i>m</i> + 4) + 3 列。固定任一层号和 <i>m</i>，改变 <i>n</i> 即得无限多个不同的例子。

### 局部秩与互译程序

1. 在无提取弱岩浆 ω-Y 的祖先表上，从第 <i>d</i> 列起计算[局部秩](Proof/R5SeriesCut.lean#L11-L40)。若复制根在此列之前，就只允许删尾。起点为 0 时，[`core`](Proof/R5SeriesWeak.lean#L18) 把局部秩还原为实际生成词的秩。
2. 当跨越起点的祖先关系满足 `Cross` 时，可以在后面的一列再切开。若两段之间没有祖先边，[`wt_add`](Proof/R5SeriesAdd.lean#L16-L26) 给出序数加法。若每个后段点在前段仅连到底行起点，[`wt_power`](Proof/R5SeriesPower.lean#L13-L17) 给出前段秩乘以 ω 的后段秩次幂。由此计算[首个 ε 数](Proof/R5SeriesJump.lean#L29-L43)和后续各次迭代。
3. 普通侧先由 [`band_path`](Proof/R5SeriesPath.lean#L72) 和 [`row_path`](Proof/R5SeriesOrd.lean#L14) 取得真实标准式，再用[逐项递推](Proof/R5SeriesRise.lean#L42-L69)与弱侧计算的局部秩比较。

[五类参数](Proof/R5SeriesCodes.lean#L14-L44)分别表示种子、末添 5 的词、末尾连续写 4 的词、普通下标 1 和普通下标至少为 2 的子项。[`readY`](Proof/R5SeriesReadY.lean#L9-L19) 读取弱词的第二个数、连续 4 的个数、紧接着的数字和总长。[`readB`](Proof/R5SeriesReadB.lean#L11-L28) 读取原生森林的内层宽度和各列长度。两个方向都会按所得参数重新生成输入，只有完全一致才输出另一侧的值。

[`graph`、`inverse` 与 `translated`](Proof/R5SeriesTranslate.lean#L25-L47) 对任意输入证明了程序的成功条件、双向互逆性和保秩性。证明还指出，不论选取哪个从弱侧全域到普通 `3211` 严格初段的序同构，它在这些点上的值都与程序相同。

### 统一的双向算法

[`R5Translator`](Proof/R5Translator.lean#L57-L69) 先尝试末添 5 的点及其两代所用的程序，再尝试末添 2 的点及其基本列所用的程序。两者都能识别种子。若一个输入有两个输出，两者的秩相同，且都在同一良序域中，所以[必定是同一个输出](Proof/R5Translator.lean#L16-L25)。由此得到[成功集合恰为并集、两个方向互逆](Proof/R5Translator.lean#L71-L77)以及[与任一全域序同构一致](Proof/R5Translator.lean#L79-L84)。

[`R5Translator.combined`](Proof/R5TranslatorSix.lean#L22-L43) 在这个基础上加入[末添 6 的点和第一代](Proof/R5SeriesSixRun.lean#L101-L123)。识别母项时，弱词长为 6，普通森林宽为 4。识别第 <i>n</i> 个子项时，两者分别为 5 + 3<i>n</i> 和 3 + 3<i>n</i>。两个方向都要重新生成完整输入并核对。第零项也会被原程序识别。一般的[合并定理](Proof/R5TranslatorMerge.lean#L30-L50)保证重叠部分的结果唯一，并给出整个并集上的互逆和保秩结论。

[`R5Translator.rows`](Proof/R5TranslatorRows.lean#L14-L34) 把末添 7、8 的两族并入 `combined`。两族的第 <i>n</i> 个子项在弱侧长为 5 + <i>n</i>，在普通侧宽为 3 + <i>n</i>。下标 1 的长度和宽度恰好与母项相同，故[识别算法](Proof/R5SeriesLadderRun.lean#L28-L48)先匹配完整母项，再推算子项下标并完整核对。`rows_iff` 给出成功集合，`rows_pair` 给出两个方向的取值，`rows_translated` 证明它们保秩并和任一全域序同构一致。

[`R5Translator.peaks`](Proof/R5TranslatorNine.lean#L13-L40) 再并入末添 9 的母项及双方第一代。[识别程序](Proof/R5SeriesNineProgram.lean#L15-L59)在弱侧先检查完整母项、末添 5 和末添 7 的词，再按长度计算子项下标。普通侧检查第四列是否存在，是否含有附加森林，以及这一列中的项数。`peaks_child` 对两个方向分别取各自的真实基本列作输入。

[`R5Translator.direct`](Proof/R5TranslatorDirect.lean#L13-L36) 先用 `figuresFast` 处理上述有限路径和第二父号归零后的一代，再调用 `peaks`。`figuresFast` 的两个方向都只需普通展开。[`figuresFast_eq`](Proof/R5SeriesFigureFast.lean#L41-L44) 与 [`direct_eq`](Proof/R5TranslatorDirect.lean#L22-L32) 证明对任一原始输入，新程序都与用双方展开定义的程序有相同返回值。[`direct_iff`](Proof/R5TranslatorDirect.lean#L15-L17) 给出精确的成功范围，重叠处由秩唯一性保证一致。

## 双裸头和单出口代换

固定层号 <i>K</i> ≥ 0，记 <i>A</i> = `(1,K+4,2,K+6,4)`。它在普通侧的像是上文的 <i>L</i><sub><i>K</i>+1</sub> 后接一列 `(1,1)`。以下判断都针对相应的生成域。

从 <i>A</i> 起、到 <i>A</i> 后添 8 之前，考虑以 <i>A</i> 为前缀的弱词。若此后的每个数与其左边最近的严格较小数之差至少为 2，就可以[逐位还原双裸头列](Proof/R5SeriesFigureAnyWords.lean#L54-L63)。反过来，普通侧在对应前缀后接任意多列双裸头，就能[从列读回弱词](Proof/R5SeriesFigureAnyRun.lean#L85)。裸头指附高为空的头。这一部分由 `doubles` 处理。

若双裸头条件首次失效，可以先在两侧定位[最后一个匹配的前缀](Proof/R5SeriesFigureGateNew.lean)。取满足 [`Roof`](Proof/R5SeriesFigureGate.lean#L66) 的前缀 <i>p</i>，出口父号 <i>r</i> 为正时，把严格低于 <i>p</i> 的正指标 <i>q</i> 代入，得到 [`pack`](Proof/R5SeriesFigureAnchorRaw.lean#L19) 的像 <i>s</i>。[指标](Proof/R5SeriesFigureAnchorStack.lean)可以包含空列。两侧的指标无需等长。父号在这里按程序内部从 0 计。零父号时另用[加法分解](Proof/R5SeriesFigureZeroTotal.lean)。

### 从下一个 ε 数到 ζ 数

从完整像 <i>s</i> 起，弱侧添 4，普通侧添一个双头列，得到严格高于原秩的第一个 ε 数。添 `4,5` 得到[有限次取下一 ε 数的上确界](Proof/R5SeriesFigureWaveDirect.lean)。继续迭代可得[第二级上确界](Proof/R5SeriesFigureCycleDirect.lean)。每一步都要检验字面记号是否真实生成。

设 <i>s</i> 的秩为 ε<sub>ξ</sub>。要接入另一个指标 <i>t</i>，弱侧先添 4，再把 <i>t</i> 的弱词去掉前两数，其余各数加 3 后接上。普通侧用[同一构造的列公式](Proof/R5SeriesFigureArch.lean#L21-L22)。若 <i>t</i> 的秩为 β，且满足下述接入条件，则[结果的秩](Proof/R5SeriesFigureArchPrice.lean#L58-L63)为 ε<sub>ξ + ω<sup>β</sup></sub>。

这里有一个影响上界的[紧邻条件](Proof/R5SeriesFigureArchEntry.lean#L21)。设 <i>j</i> 是 <i>p</i> 的末列号。若 <i>j</i> = <i>r</i> + 1，且第 <i>r</i> 列的首父号为 0，就称为紧邻。对于同层的正指标，[第一次接入的精确判据](Proof/R5SeriesFigureArchOptimal.lean#L47-L60)分成两种情形。

- 紧邻时，指标至多为原来的 <i>q</i>。极限处取 <i>q</i> 的后继再作 `pack`。直接在 <i>s</i> 后接 `4,6` 的记号和对应的普通列都[不生成](Proof/R5SeriesFigureArchEndpoint.lean#L33-L45)。
- 其余情形可以在 <i>s</i> 后添 `4,6`。这个点的秩是严格大于原秩的[第一个 ζ 数](Proof/R5SeriesFigureArchZeta.lean#L63-L81)，即 ε 数枚举函数的不动点。可以接入严格低于此点的任何正指标。

继续代入时，后一个指标[不超过前一个](Proof/R5SeriesFigureArchMaximum.lean#L89)。[分解唯一性](Proof/R5SeriesFigureArchUnique.lean)使程序能从任一侧读回各段。[`arches`](Proof/R5SeriesFigureArchRun.lean) 还要递归读出内部指标。接入判据本身只保证相应记号可生成。

## 局部指数和覆盖范围

取加法主项的[半开区间](Proof/R5GlobalPowerWeak.lean#L15-L23)，从 `(1,K+4)` 到 <i>A</i> 之前。弱侧判据要求词非空，去首位后不含 1。设层根 `(1,K+4)` 的秩为 <i>b</i>。区间内每个这样的词都有[秩分解](Proof/R5GlobalLevel.lean#L40-L44) <i>b</i> · ω<sup>δ</sup>，其中 δ 是[祖先表从位置 2 起的权](Proof/R5ExpAdd.lean#L18)。

记 <i>L</i>(α) 为从 α 反复取下一个 ε 数所得的上确界，记 <i>D</i>(α) = sup<sub><i>n</i> &lt; ω</sub> <i>L</i><sup><i>n</i></sup>(α)。前者是严格大于 α 的首个 ε 极限。后者取遍有限次迭代，含零次。[局部构造](Proof/R5ELimitRank.lean)在底数为 1 或 ε 极限且低于层根时，用后缀 `4,5` 实现一次 <i>L</i>。两侧第 <i>n</i> 个子项都实现连续 <i>n</i> + 1 次 ε 后继。

[局部归纳](Proof/R5ELimitIter.lean#L85)给出 δ &lt; <i>D</i>(1) 的全部覆盖。这里的比较只限制局部指数。程序通过[合并及递归](Proof/R5TranslatorReach.lean)把 `arches` 接入各层，加上有限和、后继、幂式与跨层变换。[`initial`](Proof/R5TranslatorUnified.lean#L53-L56) 把整个覆盖结果传给 `unified`。运行时只读数字串或列，秩和局部指数用于证明其正确性。

### 统一程序的边界

`MissingY` 和 `MissingB` 分别在弱词和普通森林上判别递归后还需处理的主项。[等秩点的两个判断一致](Proof/R5TranslatorUnified.lean#L65-L86)。若要证明程序覆盖全域，只须证明一侧的生成域中没有这种主项，反向也成立。

取第 <i>K</i> 层末添 8 或 9 的母项秩 α，考察第 <i>K</i> + 1 层。程序能译出[局部指数为 <i>L</i>(α) 的一对旧缺项](Proof/R5ELimit.lean#L136)。而在 δ = <i>D</i>(α) 处，[`frontier`](Proof/R5TranslatorFrontier.lean#L151-L162) 给出一对真实生成且等秩的输入，两个方向都返回 `none`。证明还排除了新增代换程序在这一层补上该点的可能。区间 α ≤ δ &lt; <i>D</i>(α) 内没有命中上述主项判据的点，区间内部的递归调用仍可能用到更低的缺项。

另一个缺项是[二项种子 `(1,3)`](Proof/R5TranslatorSeeds.lean#L76-L89)。`not_total` 针对这里定义的程序。三域等式给出的序同构仍在全部标准输入上存在。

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

## 弱侧的一般展开

本节用 <i>k</i> 表示串的第二个数。取 <i>k</i> ≥ 3，令 <i>Y</i><sub><i>k</i></sub> = (1,<i>k</i>,3)。对每个自然数 <i>n</i>，[`y_digits`](Proof/R5PointWeakGeneral.lean#L12-L15) 和 [`y_expand`](Proof/R5PointWeakGeneral.lean#L50-L53) 证明第 <i>n</i> 个子项以 (1,<i>k</i>) 开头，随后按 0 ≤ <i>i</i> &lt; <i>n</i> 依次拼接

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/triad-11-dark.svg">
    <img alt="(2^(i+1), k − 2 + 2^(i+2))." src="equations/triad-11-light.svg">
  </picture>
</p>

例如，前三个子项分别为 (1,<i>k</i>)、(1,<i>k</i>,2,<i>k</i> + 2) 和 (1,<i>k</i>,2,<i>k</i> + 2,4,<i>k</i> + 6)。源码中的参数 <i>K</i> = <i>k</i> − 2，`pairs K n` 定义上面的串。[`first` 与 `second`](Proof/R5PointWeakGeneral.lean#L57-L61) 分别核对下标 1、2。

从下标 2 的子项再走一步 0，得到 <i>A</i><sub><i>k</i></sub> = (1,<i>k</i>,2,<i>k</i> + 2,4)。对 1 ≤ <i>t</i> ≤ <i>k</i> + 6，[`extension_path`](Proof/R5PointWeakGeneral.lean#L74-L76) 证明从同一个子项可达 <i>A</i><sub><i>k</i></sub> ⌢ (<i>t</i>)。[`ext_zero`](Proof/R5PointWeakGeneral.lean#L85) 给出每个延长串的第零子项恰是 <i>A</i><sub><i>k</i></sub>。

[`strict`](Proof/R5PointWeakGeneral.lean#L92-L95) 把这些串的秩严格夹在种子 (1,<i>k</i>) 与 (1,<i>k</i> + 1) 的秩之间。[`entry_lub` 与 `ext_lub`](Proof/R5PointWeakGeneral.lean#L109-L114) 还证明 <i>A</i><sub><i>k</i></sub> 及 <i>t</i> ≥ 2 的上述延长串的秩均为其全部子项秩的上确界。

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

对于末项为 9 的串，[`rows`](Proof/R5PointWeakNine.lean#L291-L299) 还确定了山图的父边。将新增列从 0 编号，第 <i>i</i> 列有 <i>i</i> + 3 条数值父边，分别连向紧邻前列的同一行，见 [`Rows`](Proof/R5PointWeakNine.lean#L262-L265)。

以上计算尚未给出 <i>A</i> 和 <i>J</i> 等秩的跨系统证明。
