# 普通 BTBMS 与无提取弱岩浆 ω-Y 的可计算互译

[原作者 zball-bz 的算法](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/cpp/src/convert.cpp#L121-L206)以有限表为输入，目标是在所有标准弱词和普通 `3211` 以下的标准式之间逐项换算。两侧均含空项。[证明稿](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/PROOF.md#L1-L15)引用的[抽象序同构](Proof/R5WEquality.lean)已经给出每个输入的唯一等秩对象。这里进一步研究能从原始数据算出这个对象的程序。

## 全域还需证明什么

**完整算法的正确性仍未证明。** [外层定理](Proof/R5ZCantorHeadNative.lean#L23-L69)接受两个有限下标实头程序作为参数。一个实头是拆去孩子和普通尾以后留下的头部，支撑是其普通弱区实际用到的 ε 叶。每个输入支撑有限，下标可以有空档。[`Core` 和 `Undo`](Proof/R5ZCantorHeadCore.lean#L16-L36)要求以下三件事。

1. 弱侧每个有限下标实头都能译出普通实头，实际支撑逐个对应，并且程序严格保序。
2. 从普通侧出发也满足同样的条件。
3. 弱侧译出后再反译，得到原实头。

从这三条出发，已由[有限下标实头的良序](Proof/R5ZHeadWF.lean)和[良序同构的唯一性](Proof/R5ZHeadNatural.lean)推出另一方向的还原以及重编号相容性。因此 `Laws` 下的 `graphY`、`graphBT` 对任意原始输入给出成功当且仅当两端标准且等秩，`acceptsY`、`acceptsBT` 确定定义域，`ordered` 给出严格保序。要用于 zball 的整个算法，还需对具体 `head`、`resolve` 和 `convertTip` 完成以上三条，包括内部递归、跨侧降层和收费反演。[作者对当前证明的说明](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/STATUS.md#L3-L13)也区分了往返测试和保秩性。

## 已证明的三个严格初段

一次双裸字母换算允许先把字母拆成树。限制整枚字母和限制树上的每个实头，得到的范围不同。

| 程序 | 精确定义域 | 主要定理 |
|---|---|---|
| `Queries.first` | 两侧秩严格小于 ε<sub>ω</sub> 的标准项 | [与有限下标程序相同](Proof/R5ZCantorQueryFirst.lean#L102)，[等秩图](Proof/R5ZCantorLabels.lean) |
| `Queries.Seven.program` | 标准弱词严格小于 (1,2,4,7)，普通标准表严格小于 `[[],00,11]` | [正向、反向、接受判据与保序](Proof/R5ZCantorSevenDomain.lean#L21-L66) |
| `R5ZSiteTwo.program` | 标准弱词严格小于 (1,2,4,7,7)，普通标准表严格小于 `[[],00,11,11]` | [两方向、接受判据和严格序](Proof/R5ZSiteTwo.lean#L92-L165) |

这里 `00` 和 `11` 分别表示父号为 0 和 1 的双裸列，按 Lean 的零基编号。第二行的两个端点由[独立字面证书](Proof/R5ZCantorSeventh.lean#L14-L18)配对，均被 `Seven.program` [拒绝](Proof/R5ZCantorSevenGraph.lean)。只允许最小实头仍可有[任意高的树](Proof/R5ZSiteMin.lean)。例如 (1,2,4,5) 已被第二个程序接受，它的秩[恰为 ε<sub>ω</sub>](Proof/R5ZCantorSevenLimit.lean#L72-L98)。

在[完成构建](BUILD.md)后，可将以下内容保存为 `Example.lean`，用 `LEAN_PATH="$PWD/.build/proof:$PWD/.build/upstream:$LIBS" lean Example.lean` 运行。

```lean
import R5ZCantorLiftNext
open R5Z.Cantor.Queries.Seven

def back (x : List Nat) :=
  (program.toOrdinary x).bind program.toWeak

#eval back [1,2,4,5]
#eval back [1,2,4,6,8,9,7,5]
#eval back [1,2,4,7]

open R5Z.Cantor.Queries

def liftRound (x : List Nat) :=
  let g := LiftRun.toB (fun _ => none)
  let j := LiftRun.toY (fun _ => none)
  (Heads.fromY g x).bind (Heads.fromBT g j)

#eval liftRound [1,2,4,7]
#eval liftRound [1,2,4,7,7]
#eval liftRound [1,2,4,7,7,1]
#eval liftRound [1,2,4,8]
```

前两项返回含原词的 `some`，第三项返回 `none`。[最小实头上的一致性](Proof/R5ZCantorSevenHead.lean)还保证，任何一对在两端最小实头上给出正确值的头程序，接入同一外层后都会在第二个初段上得到相同答案。

`liftRound` 执行两侧的升层程序，碰到需要单独解析的稳定头便返回 `none`。后三个成功例子展示了两枚旧端点及后继项的往返。最后一例 (1,2,4,8) 触发了这个人为选定的停止条件。

## 真实升层保证覆盖到哪里

设 α 是第三行端点 (1,2,4,7,7) 的秩，β 是严格大于 α 的最小 ε 数。[前两枚实头的准确程序](Proof/R5ZSiteTwo.lean#L75-L83)拒绝第三行的端点。[实际递归程序](Proof/R5ZCantorLiftNative.lean)对任意稳定头解析器都能处理这个端点及其下方所有标准项。更强地，两端秩严格小于 β 时，`nextY` 和 `nextB` 给出[精确等秩关系](Proof/R5ZCantorLiftNext.lean#L40-L47)，`roundY`、`roundB` 和 `ordered` 给出[成功、双向还原及严格保序](Proof/R5ZCantorLiftNext.lean#L48-L69)。β 是保证覆盖的下界，尚未确定该递归程序的完整定义域。

证明用到任意正规式的 ε 叶均不超过整项的秩。整项低于 β 时，每枚 ε 叶的秩至多为 α，因而每个字母都落在已证明的[前三枚实头树](Proof/R5ZCantorLiftTriple.lean)中。实头 [(4)](Proof/R5ZCantorLiftFirst.lean)、[(4,7)](Proof/R5ZCantorLiftSecond.lean) 和 [(4,7,7)](Proof/R5ZCantorLiftThird.lean) 都能在升层中处理，整个计算无需调用稳定头解析器。

## 从实头到标准输入

[双裸词判据](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/PROOF.md#L162-L227)要求字母有序、每一枚字母可用、支撑中每个 ε 叶的编码都严格小于整词。Lean 在[弱侧](Proof/R5ZYFirst.lean)和[普通侧](Proof/R5ZBTFirst.lean)证明了精确反读条件。[树的支撑和反向挂接](Proof/R5ZCantorSiteNative.lean)将整枚字母换算落实到实头和普通尾。共同表中的临时编号只需保持比较。回到原生项后，[双向的秩支配与单向还原](Proof/R5ZCantorQueryInverse.lean)才给出绝对等秩。

[外层递归的路径界](Proof/R5ZCantorQueryPath.lean#L14-L55)来自每次实际支撑调用时最大字母重量的严格下降。弱侧用词长，普通侧用展开扫描长度。两侧都可取最大重量加一作为预算。[普通实头的升层递归](Proof/R5ZCantorClimbBT.lean#L20-L32)允许上层表示变长，改用可见列的权重和末位修正，直到遇见稳定头或没有子调用。弱侧用去掉普通区后保留的长度和末位标记。[两侧的下降定理](Proof/R5ZCantorLiftClimb.lean#L19-L68)证明非稳定实头的所有递归调用严格变小、有限下标保持，升层后在原侧反装一定恢复原头。换侧后的反装还需证明新词属于目标侧的升层值域。[弱侧无高名的例子](Proof/R5ZRaiseImageY.lean#L58)说明单独压名和共用名表时必须区分下标缺口。直接读有限下标时还要核实调用域，[同后缀的两个输入](Proof/R5ZCantorGuard.lean#L46)说明其必要性。

[全词首败的收费定理](Proof/R5ZFeeActiveJoint.lean)涉及首次越界的位置。仅从第 2 列起检查越界时，即使满足对应的五项局部条件，[反例](Proof/R5ZFeeRelativeReject.lean#L28)也排除了将原结论逐字推广的做法。相关的[标准 ε 输入](Proof/R5ZFeeRelativeInput.lean#L58)能读回原词。这个反例限定了辅助引理的适用范围，尚未发现由此导致的标准输入错译。

## 独立对照和链的边界

Phyrion 的[普通侧和 1-Y 的闭段对应](https://github.com/Phyrion1343/TBMS-1Y-Lean/blob/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/README.md#L13-L21)与[标准化到弱 ω-Y](https://github.com/Phyrion1343/1Y-OmegaY-Normalization-Lean/blob/9f424b41abc55520f2f99bd2564f9bcb27d81f40/README.md#L20-L41)给出另一条计算路径。由此所得的 [`R5Low.run`](Proof/R5ZLowEndpoint.lean#L14-L47)包括普通 `311` 这个端点。另有[四位词](Proof/R5ZCantorWindow.lean#L32-L48) (1,<i>k</i>+3,2,<i>j</i>+5)，其中 <i>j</i>、<i>k</i> 为自然数。成为标准弱词的充要条件是 <i>j</i> ≤ <i>k</i>，其[普通像及双向换算](Proof/R5ZCantorWindow.lean#L82-L94)有直接公式。[78 对短表证书](Proof/R5ZCantorSamples.lean)同时检查字面输出与原生秩。

对于[正纯链捷径](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/PROOF.md#L1551-L1595)，[九位词和普通基本列](Proof/R5ZChainRank.lean)已证交错和共尾。八位前缀 <i>Z</i> = (1,3,8,9,2,5,13,21) 满足 [ρ(<i>Z</i>) ≤ <i>R</i>(<i>C</i>[4]) < <i>R</i>(<i>C</i>)](Proof/R5ZChainNested.lean#L44-L52)。这里 <i>C</i> 是 HZY 在[叶段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/c661a684dab7905af3fdc3cc31ce1f1d77e7ade5/research/ordinal-comparisons-20261226/papers/iblp/leaf.md)和[分支](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/c661a684dab7905af3fdc3cc31ce1f1d77e7ade5/research/ordinal-comparisons-20261226/papers/iblp/arms.md)论证中使用的普通表。两套 Y 规则的引理通过[共同初段](Proof/R5ZChainHZYShared.lean)接入。接上 23 后的界以及接上 25 后与 `32110` 的等秩仍待证明。

本版的 Lean 定理针对有限词、有限森林和自然数上的算法。没有验证浏览器资源限制、C++ 到 WebAssembly 的编译或网页二进制的执行语义。
