# 无提取弱岩浆 ω-Y 的全序型与两个严格初段

[**`R5TriFinal.endpoint`**](Proof/R5TriFinal.lean#L46) 在 Lean 中无条件证明

```math
R(030111)=W=\rho_{\mathrm B}(3211).
```

这里 $`W`$ 取整个弱侧生成域。两端的秩均计入所有严格前驱，排除端点自身。三个域按各自原有的序关系两两序同构。

| 域 | 如何找到端点和读取序型 |
|---|---|
| 原版 iBLP | 从 `IBLP.D` 即 `030` 连取三次 `[1]`，得到 $`J=030111`$，即 `fromLimit 0 [3,0,1,1,1]`。[`address_path`](Proof/R5TriFinal.lean#L28) 给出路径。[`strict_rank`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Ranks.lean#L77-L125) 把 $`R(J)`$ 识别为满足 `keys X < keys J` 的所有标准图按键排序的序型。 |
| 无提取弱岩浆 ω-Y | 取所有种子 $`(1,D+2)`$ 及其经有限次合法展开得到的词，按字典序排列。Phyrion1343 的 [`Before`、`omegaType` 和 `b`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/OmegaPTO/Native.lean) 分别给出关系、全序型 $`W`$ 和种子秩 $`b_D`$。 |
| 普通 BTBMS | 从 `BTBMS.seed 3` 按 `2, 1, 1` 调用 `BTBMS.expand`，得到 $`P=3211`$，一基写作 `(0)(1^(2,2)(3))`。[`expand3211` 与 `wellOrder3211`](Proof/R5TriFinal.lean#L31-L38) 核对路径并证明[标准域的序 `Std.lt`](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Statement.lean#L30)限制在 $`P`$ 以下是良序。 |

[`iblpOmega`、`omegaBTBMS` 和 `iblpBTBMS`](Proof/R5TriFinal.lean#L55-L65) 给出三个同构。[`ranks`](Proof/R5TriFinal.lean#L68) 证明经弱侧复合得到同一个普通式，三处严格前段秩相同。同构使用经典选择，未给出可计算的记号翻译或基本列逐项对应。证明无需普通 BTBMS 整体良序或弱 Mahlo 假设。

## 证明来源与范围

HZY 的[原版 iBLP 形式化](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean)给出原操作和 `030` 以下的良基性。zball-bz 的[上界证明](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/WeakBounds.lean#L35-L46)已有 $`R(J)\le W`$。[有限树定理 `measure`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/TreeSentinel.lean#L60) 在初帧对下降关系 `Down` 可及的条件下，给出永久名序型的上界。

**将有限树下降读回原版图的数学构造归功于 HZY**，见[《弱 ω-Y 的 iBLP 地址与有限树读入》](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/ard/IBLP.md) §§2–10。本仓库形式化了每列固定五叶的情形，证明 $`W\le R(J)`$。普通侧等式直接引用本仓库的 [`R5WEquality.endpoint`](Proof/R5WEquality.lean#L10)，详见[普通侧证明](PROOF.md)。[来源表](SOURCES.md)列出构建使用的版本。

## 固定五叶为何足够

写 $`X[n]`$ 表示原生 `IBLP.op X n`。$`F_K`$ 是在 `01` 后添 $`K`$ 条同父行 $`(2,3,4,5+j)/2`$，其中 $`0\le j<K`$。[原版入口](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/At02.lean#L12-L13)和[基本列公式](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Seeds.lean#L13-L21)给出

```math
F_0=01=J[0][0],\quad F_1=02=J[0],\quad J[1]=J[2]=F_2.
```

[基本列的其余各项](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Seeds.lean#L106-L118)有 $`J[K]=F_K`$（$`K\ge2`$），故 $`R(J)=\sup_{K\ge2}R(F_K)`$。上游另证了[前两层的秩](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/OneYExact.lean#L34)为 $`R(F_0)=b_1`$、$`R(F_1)=b_2`$。

令 $`\mu(K,1)`$ 为[永久名序 `Fair.Lt K 0`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/OmegaPTO/FairExact.lean#L12) 的序型。[`sharp` 与 `cofinal`](Proof/R5TriFinal.lean#L78-L88) 给出

```math
b_K\le\mu(K,1)<R(F_K[8])<R(F_K)<b_{K+2}\qquad(K\ge1),
```

```math
\sup_{K\ge1}\mu(K,1)=W=\sup_{K\ge1}R(F_K[8]).
```

关键是[提高一维](Proof/R5TriTargetLimit.lean#L11)。在维数 $`K-1`$ 上，所有有限轮的永久名序型的上确界至少为 $`b_K`$。由 [`mu_arity`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/OmegaPTO/Minimum.lean#L86)，这些序型逐项至多为 $`\mu(K,1)`$。所以只需实现单轮。种子秩在 $`W`$ 中共尾，对 $`K`$ 取上确界即得 $`W\le R(J)`$。两列各自严格递增的证明见[共尾列比较](Proof/R5TriTargetCofinal.lean)。

HZY 论文式（1）取任意 $`r\ge0`$，每列 $`2r+5`$ 叶，从 $`F_K[2r+8]`$ 启动。这里构造了 $`r=0`$ 的启动。一般情形的 [`Start.strict`](Proof/R5TriTargetRank.lean#L56) 和 [`Start.interval`](Proof/R5TriTargetLimit.lean#L42) 仍要求相应的启动与下降证明。本仓库未据此证明一般的逐层下界 $`b_{K+1}\le R(F_K)`$ 或 $`K\ge2`$ 时的逐层等式 $`R(F_K)=b_{K+1}`$。

## 从第 8 子项到原生下降路径

1. **取出阶梯。** $`K\ge1`$ 时，[`Tiles.raw`](Proof/R5TriStartTiles.lean#L130) 将 $`F_K[8]`$ 分解成根部和八个块。[删去最后 $`K`$ 行](Proof/R5TriStartBase.lean#L88)后留下末块的阶梯。删去的是一条三点行和 $`K-1`$ 条同父行，$`K=1`$ 时只删一行。
2. **生成 23 列。** 在所得图 $`Z`$ 上取 $`Z[22]`$，按 [`expand_op`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Scan.lean#L28) 即 `expand Z 21`。保留头两列，再从 21 个复制块各取一列，列号从 0 到 22。[`grow`](Proof/R5TriStart.lean#L76) 截到列 22 的第 14 号槽。[`full`](Proof/R5TriSeedFull.lean#L103) 读出完整初帧 $`X`$。每列的[五片叶](Proof/R5TriSeedShape.lean#L10)依次是 $`1,\omega^K,\omega^K\cdot2,\omega^K\cdot3,\omega^K\cdot4`$，末边界和星标各占一对额外位置。
3. **实现任意一次 `Down`。** 先按[有限操作表](Proof/R5TriTargetRound.lean#L41)计数。若共 $`i`$ 笔，在末列装入 $`i+2`$ 个尾点。一次[水平插入](Proof/R5TriPush.lean)消耗一个尾点，整次对齐 `Forward` 和拼接由[同一次纵切](Proof/R5TriPaste.lean)完成，也消耗一个尾点。两种动作均给出 `IBLP.Path`，[`cuts` 与 `actions`](Proof/R5TriFinal.lean#L10) 已证明所需条件。最后至少舍去一列，[截回完整图](Proof/R5TriTargetPhysical.lean#L51)时秩严格下降。
4. **保留严格号。** [对原图秩归纳](Proof/R5TriTargetRank.lean#L16)得到 `Down` 可及，树秩至多为 $`R(X)`$。上游 `measure` 因而给出 $`\mu(K,1)\le R(X)+1`$。[`two_steps`](Proof/R5TriTargetStrict.lean#L23) 核实从 $`F_K[8]`$ 到 $`Z`$、从 $`Z`$ 到 $`X`$ 各有一段非空下降，故 $`R(X)+1\le R(Z)<R(F_K[8])`$。

## 普通侧各层的实际地址

仍记普通侧端点为 $`P=3211`$。父列从 1 编号，令 $`H_k`$ 表示连续 $`k`$ 列 `(2,2)`。$`L_k`$ 写作 $`(0)(1^{H_k(2)})`$，$`A_{k,m}`$ 的首列为空，第二列并排 $`m`$ 个 $`1^{H_k}`$。对每个 $`k\ge0`$，[`generated` 与 `first`](Proof/R5TriProbePath.lean#L77-L92) 从 `seed 3` 逐步核对以下地址。$`0^j`$ 表示连续 $`j`$ 个下标 0，$`k`$ 占一个下标。

```math
[2,1,1,k,1]\,0^k\,[1]\,0^{k+1}\longrightarrow L_k,
\qquad L_k[n]=A_{k,n+1}.
```

把种子号 3 写在最前面，$`L_0,L_1,L_2`$ 依次为 `32110110`、`3211110100`、`321121001000`。对每个 $`k\ge0`$，[`return_step` 与 `bounds`](Proof/R5TriProbeRank.lean#L20-L58) 给出

```math
L_{k+1}[0]=P[k],\qquad
\rho_{\mathrm B}(L_k)<\rho_{\mathrm B}(P[k])<\rho_{\mathrm B}(L_{k+1}).
```

[$`L_k`$ 在 $`P`$ 以下严格递增且共尾](Proof/R5TriProbeRank.lean#L60-L76)，其秩的上确界是 $`W`$。固定 $`k`$ 后，[各个 $`A_{k,n+1}`$ 在 $`L_k`$ 以下严格递增且共尾](Proof/R5TriProbeRank.lean#L78-L111)。这些都是普通侧的结论。

## 同下标的跨系统严格比较

令 $`s_{k+1}=(1,k+3)`$，$`b_{k+1}=\rho_\omega(s_{k+1})`$。对所有自然数 $`k,n`$，[`all_children`](Proof/R5HighLow.lean#L15) 与 [`all_seeds`](Proof/R5HighLow.lean#L24) 给出

```math
\rho_\omega(s_{k+1}[n])<\rho_{\mathrm B}(L_k[n]),\qquad
b_{k+1}\le\rho_{\mathrm B}(L_k)<\rho_{\mathrm B}(P[k]).
```

- $`k>0`$ 时，先用[逐列系数界](Proof/R5HighLowGeometry.lean)确定边的编码长度，再在[实际初图](Proof/R5HighStart.lean)中找到所需的头。[逐块模拟](Proof/R5HighLowDynamics.lean)保证弱侧的每个后继都能被普通侧的严格下降覆盖。
- $`k=0`$ 时，[裸头复制](Proof/R5HighLowBareCopy.lean)和[父链保持](Proof/R5HighLowBareDynamics.lean)给出[单独的模拟](Proof/R5HighLowZero.lean)，包含 $`n=0`$。

逐项比较是严格的。取上确界后得到非严格界，因而还允许对应的种子等秩。这个证明直接使用无提取弱岩浆规则。

**辅助结果的条件。** HZY 的[有限整数点与极限](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/y_btbms/integers.zh.md)讨论了 $`L_1`$ 与带提升 1-Y 的关系。[`R5TriAnchor`](Proof/R5TriAnchor.lean#L21-L48) 核对 `anchor` 即 $`L_1`$、`jump`、`peak` 的普通生成路径及 `peak[n] = ladder n`。同文件的 [`jump_limit`](Proof/R5TriAnchor.lean#L70) 证明，若 $`a=\omega^a`$、$`z_0=a`$ 且 $`z_{n+1}=a\cdot\omega^{z_n}`$，则 $`\sup_n z_n`$ 是严格大于 $`a`$ 的最小 ε 数。把此结论用于具体森林还需要验证秩的递推式。

在 $`L_1`$ 以下的良序中，[`lower` 与 `upper`](Proof/R5TriAnchorTransfer.lean#L32-L85) 分别给出两条条件推论。

- 若无界多个带提升 1-Y 种子各能与某个 $`L_1`$ 以下的标准式配对，且各自的配对关系 `Covers` 能把每次展开送到更小的普通标准式并保持配对，则 $`b_2\le\rho_{\mathrm B}(L_1)`$。
- 若无界多个 $`n`$ 满足 `Present n`，即 $`L_1[n]`$ 的严格初段可序嵌入某个由 `Bare.plus k` 证明良序的呈示，其中 $`k>0`$，则 $`\rho_{\mathrm B}(L_1)\le b_2`$。

[弱侧样例](Proof/R5TriAnchorSamples.lean)只作有限复算。上述两个前提尚未在此证明。三域同构保证等秩点存在，本仓库尚未形式化 $`L_k`$ 与指定弱种子 $`(1,k+3)`$ 的逐层等秩关系。

## 普通侧的七个点

仍记 $`F=3211`$，父号按通常写法从一开始。令

```math
L=L_1,\qquad J=L(1,1),\qquad D=J(3,3,3),\qquad T=J(3^{(4)}).
```

[`strict` 和 `narrow`](Proof/R5PointAnchorFinal.lean#L50-L76) 给出普通标准域中的位置

```math
F[0]<L<J<J(3)<J(3,1)<J(3,3)<D<T<F[1]<L_2.
```

这里 $`R`$ 表示普通侧严格初段的序型。由 [`term_zero` 与 `term_rank`](Proof/R5PointAnchor.lean#L59-L90) 以及 [`seed_fixed` 与 `J_rank`](Proof/R5PointAnchorSeed.lean#L101-L107)，有

```math
J[0]=L,\qquad R(J[n+1])=R(L)\cdot\omega^{R(J[n])},\qquad R(J)=\varepsilon^+(R(L)).
```

$`\varepsilon^+(\alpha)`$ 是严格大于 $`\alpha`$ 的最小 ε 数。另有 $`D=T[2]`$，并且 [`peak_cofinal`](Proof/R5PointAnchorFinal.lean) 用一条对角列给出 $`R(T)=\sup_n R(T[n+2][n])`$。

## 弱侧的六组展开

令 $`A=(1,4,2,6,4)`$，$`X_t=A\frown(t)`$。串的拼接记为 $`\frown`$。下表中的每行在固定前缀后，依次拼接所有指定的块。$`n`$ 可为零，空范围不添任何项。

| 展开 | 固定前缀 | 依次拼接的块 | 证明 |
| --- | --- | --- | --- |
| $`A[n]`$ | $`(1,4)`$ | $`(2+i,6+i)`$，$`0\le i\le n`$ | [`a4_children`](Proof/R5PointWeakCopy.lean#L275) |
| $`X_5[n]`$ | $`A`$ | $`(4)`$，重复 $`n`$ 次 | [`expand5`](Proof/R5PointWeakLine.lean#L238) |
| $`X_6[n]`$ | $`A`$ | $`(5+3i,9+3i,7+3i)`$，$`0\le i<n`$ | [`expand6`](Proof/R5PointWeakTriple.lean#L164) |
| $`X_7[n]`$ | $`A`$ | $`(6+2i)`$，$`0\le i<n`$ | [`expand7`](Proof/R5PointWeakLine.lean#L243) |
| $`X_8[n]`$ | $`A`$ | $`(p_i)`$，$`0\le i<n`$ | [`expand8`](Proof/R5PointWeakLine.lean#L246) |
| $`X_9[n]`$ | $`A`$ | $`(8\cdot 2^i)`$，$`0\le i<n`$ | [`expand9`](Proof/R5PointWeakNine.lean) |

其中 $`p_0=7`$，$`p_{i+1}=p_i+4+i`$。[实际路径](Proof/R5PointWeak.lean#L105-L157)还给出 $`(1,4,3)[2]=X_{10}`$，以及从 $`A`$ 到 $`X_5,\ldots,X_{10}`$ 的严格秩链。[基本列共尾性](Proof/R5PointWeakSteps.lean)适用于 $`A`$ 及这六个延长串。

以上计算尚未给出 $`A`$ 和 $`J`$ 等秩的跨系统证明。
