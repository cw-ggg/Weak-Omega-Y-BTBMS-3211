# 普通 BTBMS 与无提取弱岩浆 ω-Y 的可计算互译

[原作者 zball-bz 的算法](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/cpp/src/convert.cpp#L121-L206)以有限表为输入，目标是在所有标准弱词和普通 `3211` 以下的标准式之间逐项换算。两侧均含空项。[证明稿](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/PROOF.md#L1-L15)引用的[抽象序同构](Proof/R5WEquality.lean)已经给出每个输入的唯一等秩对象。这里进一步研究能从原始数据算出这个对象的程序。

## 全域还需证明什么

**完整算法的正确性仍未证明。** 两个方向的程序各把一枚字母拆成树，去掉孩子和普通尾以后剩下实头。普通弱区中实际出现的 ε 叶构成支撑。下标可以有空档。升层在稳定实头上产生自返，此时[原程序](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/cpp/src/convert.cpp#L121-L182)转入 `resolve` 读树、换树、写回。换树时，偶头还可能调用实头程序。

[有限计算判据](Proof/R5ZCantorLiftCriterion.lean#L43-L61)将[完整实头定律](Proof/R5ZCantorHeadNative.lean#L32-L51)等价地改写为以下三个条件。这里量化所有普通支撑全为有限下标的稳定实头，预算可随输入变化。验证有限组样例不足以判定这个条件。

1. 每一侧的每个这种输入都有一次预算足够的成功运行，输出为另一侧实头，实际支撑逐项按同下标换侧。
2. 在同一侧取两个不同输入，任取两次成功运行，严格次序保持。两个预算可以不同。
3. 每次从弱侧出发的成功运行都能找到一个反向预算，还原原头。

[双向归纳](Proof/R5ZCantorLiftInduct.lean)把全部稳定头放在第零层。其余实头按升层后的实际调用深度加入。[任意有限下标实头都在某层](Proof/R5ZCantorLiftLevels.lean)。比较两项时，用两册分别合并排序后的[共同编号](Proof/R5ZLiftAcrossOrder.lean)传递每个高名的严格界，继而证明[目标确有原像](Proof/R5ZCantorLiftLand.lean)。这一步只要求候选本身的支撑、顺序和字母条件。它让反向装配和不同深度之间的比较能在同一归纳中完成。证明依据为 zball 的[升层与自返论证](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/full/template_self.md#L63-L119)。

由此得到的[全域条件定理](Proof/R5ZCantorLiftBridge.lean#L44)和[外层定理](Proof/R5ZCantorHeadNative.lean#L49-L67)给出双向成功当且仅当两端标准且等秩，同时确定定义域并保证严格保序。仍待核查一般稳定头的满价和转交、偶头内部调用界以及普通侧多处改写的逆向恢复。

### 怎样处理首个尚未配对的稳定头

依照 zball [第 11.5 节](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/PROOF.md#L893-L944)，两侧都保留原来的名字编号，按稳定头的顺序取[已配初段的并](Proof/R5ZCantorLiftFrontierUnion.lean)。在两侧截点之前，[式 (11.8)](Proof/R5ZCantorLiftFrontierPaired.lean#L19-L32)把已有配对延伸到此前所有许可实头，保留支撑和局部换名。某侧已经用尽时，取该侧全段。

对首个未配头，如果每项回调都落到严格较早的许可头，就能给[这一组请求](Proof/R5ZCantorLiftFrontierCalls.lean)取共同的执行预算。两侧分别用有限旧表试算。[相遇引理](Proof/R5ZCantorLiftFrontierStep.lean)证明，只要两个候选都合格、高于旧段，而且交叉比较保持严格次序，它们就恰好互译。[全域推论](Proof/R5ZCantorLiftFrontierNative.lean#L14-L40)仍需在一般读写和收费规则上验证这些条件。

现在可在所有已配初段的并上应用一次这个论证。先看源端读树。对一般偶头，程序会压紧名字、调用另一层的换算，再展开名字。在已配段和相应的局部读写条件下，[反向换树](Proof/R5ZCantorLiftFrontierRecover.lean#L51-L70)可沿用同一预算与起始编号。调用日志保留次序，每一对输入输出交换位置。这里还没有给新候选预设全局许可。

比较时，两份成功记录的临时编号和深度可以不同。[合并实际用过的名字](Proof/R5ZFrontBook.lean)并增加比较所用的深度，仍保留程序原来的结果和日志。要求比较始终使用原有固定深度会漏掉[已经成功的运行](Proof/R5ZFrontBookChecks.lean)。在[读树和物理首差条件](Proof/R5ZCantorLiftFrontierGrade.lean#L16-L69)下，只需比较涉及新端点的两份相反方向的轨迹。

[端点定理](Proof/R5ZCantorLiftFrontierDiagnostic.lean#L25-L60)还需要每个实际存在的首缺头能读写成功，两侧森林能表示相应实头的支撑，并能验证[普通侧的首槽上界与低额返回，弱侧的入口与收费退回](Proof/R5ZCantorLiftFrontierIssue.lean)。这些一般条件仍待证明。

## 共尾种子和两种展开的分歧

对任意自然数 <i>k</i>，外部父号从 1 开始，第二列只含一个头。它的附高先放 <i>k</i> 列双裸，再放一列单裸。于是有

**(1,<i>k</i>+3) ↔ (0)(1<sup>(2,2)<sup><i>k</i></sup>(2)</sup>)**。

例如 (1,3) 对应 `(0)(1^(2))`，(1,4) 对应 `(0)(1^((2,2)(2)))`。[弱侧读树](Proof/R5ZStableScanYFamily.lean)、[普通侧读写](Proof/R5ZStableLineBT.lean)和[弱侧反读](Proof/R5ZStableLineY.lean)接入[实际森林换侧](Proof/R5ZCantorLiftLine.lean)。森林预算取 5，任意正的实头预算都足够。普通侧读写器在此只覆盖上述单树分支。整词程序包含标准性检查和反向复核，给出[双向执行、等秩、共尾性以及四位词的精确图](Proof/R5ZCantorLiftCofinal.lean#L20-L43)。

[混合正规式定理](Proof/R5ZCantorLiftLineGraph.lean)允许各 ε 叶独立取自两位种子或下表第五行所覆盖的低段。只要输入标准且满足该叶条件，整词正逆换算、等秩和严格保序均有保证。共尾性允许任意高的输入，不能据此断言中间所有标准项都已覆盖。

两个系统中的 Y 展开须分开计算。[按弱侧标准父词的字典序](Proof/R5ZYLiftPositionWeak.lean#L11)，最早分歧在 (1,4)。复制次数从零开始，[恰在 0、1 两次相同](Proof/R5ZYLiftPositionNative.lean#L71)。

| 展开规则 | 复制两次的结果 | 结果按弱侧读出的字母 |
|---|---|---|
| 带提取和复制提升的 1-Y | (1,3,9) | `[4,9,23]` |
| 无提取弱岩浆 ω-Y | (1,3,10) | `[4,9,24]` |

弱侧复制次数至少为 2 时，[每个子项都进入稳定分支](Proof/R5ZYLiftPosition.lean#L59)。只处理简单收费的局部读树器在第一个满价处[返回空结果](Proof/R5ZYLiftPosition.lean#L116)。[原程序的满价分支](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/cpp/src/read_y.cpp#L260-L351)另有相应处理。未由此推出原程序拒绝这些输入。

## 复制提升附近的整词换算

[同一程序](Proof/R5ZCantorLiftFullRun.lean)先尝试单树分支，再处理满价。下表两行左侧都按弱岩浆 ω-Y 读取，右侧用一基父号。每行正反向的实头预算取任意正数都足够。

| 弱侧输入 | 普通 BTBMS | 末笔 |
|---|---|---|
| (1,3,9) | `(0)(1^(2,2),1)` | 裸头 |
| (1,3,10) | `(0)(1^(2,2),1^(2))` | 附一列单裸 |

两端的[分支选择](Proof/R5ZCantorLiftFullPort.lean)、[满价换树](Proof/R5ZCantorLiftFullHead.lean)和[单树换算](Proof/R5ZCantorLiftFullSeed.lean)都在实际读写器上验证。弱侧计算[各行的收费和转交](Proof/R5ZFullReadYPrice.lean)，逆向[逐行分配并补表](Proof/R5ZFullWriteYPair.lean)。普通侧有[实际三遍及反演](Proof/R5ZFullBTPair.lean)，[两个目标](Proof/R5ZFullPairRankNative.lean)均为严格低于 3211 的标准表。换树中没有偶头调用。整词出口有[普通侧反向提议和正向复核](Proof/R5ZCantorLiftFullAtom.lean)。

**两行均已证明整词往返，第二行还证明了[绝对等秩](Proof/R5ZCantorLiftTowerExact.lean#L32-L33)。** 对应的两个弱侧词已经[校准](Proof/R5ZFullPairRankBridge.lean)为带提升 1-Y 的 (1,3,9) 与 (1,4)。更一般地，任意 <i>n</i> ≥ 1 时，弱侧 (1,4)[<i>n</i>] 的秩等于 1-Y 的 (1,<i>n</i>+2) 的秩，见[整数位置证明](Proof/R5ZFullPairRankInteger.lean)及[双向标准化](Proof/R5ZFullPairRankPosition.lean)。普通侧的对应位置参见 HZY 的[整数篇](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/c661a684dab7905af3fdc3cc31ce1f1d77e7ade5/research/ordinal-comparisons-20261226/papers/y_btbms/integers.zh.md#L5-L32)。

## 弱侧 (1,4) 的全部基本列子项

以下从 0 开始编号。记 <i>b</i><sub>i</sub> 为弱侧 (1,4) 的第 <i>i</i> 支，<i>T</i><sub>i</sub> 为它的普通译表。第二列中的三种槽用一基父号表示，`S` 表示 `1^(2,2)`，`I` 表示 `1^(2)`，裸槽直接写 `1`。相邻的 `S` 分别附带自己的双裸森林。

| 支号 | 弱侧输入 | 普通译表 |
|---|---|---|
| 0 | (1) | `(0)` |
| 1 | (1,3) | `(0)(I)` |
| 2 | (1,3,10) | `(0)(S,I)` |
| 3 | (1,3,10,37) | `(0)(S,S,I)` |
| 4 | (1,3,10,37,151) | `(0)(S,S,S,I)` |

**任意 <i>i</i> ≥ 2 时，第二列恰有 <i>i</i>−1 个 `S`，随后一个 `I`。** [整列往返定理](Proof/R5ZCantorLiftTowerAll.lean)对任意正的实头递归预算成立。程序不需要输入支号，还可以[自动计算预算](Proof/R5ZCantorLiftTowerChildren.lean#L32-L36)。同一程序也处理 [(1,3,9)](Proof/R5ZCantorLiftTowerRun.lean#L50-L81) 和[所有两位种子](Proof/R5ZCantorLiftTowerSeed.lean)。

弱侧先[读出实费和森林](Proof/R5ZFullReadY.lean)。普通侧按[三遍正逆变换](Proof/R5ZFullTowerBT.lean)和[逐包读写](Proof/R5ZFullTowerPacket.lean)处理同一列中的多个独立附高。换树预算为 2<i>i</i>+3。逆向按树深[逐行写回](Proof/R5ZFullRealYFamily.lean#L34-L83)，补齐付款表并解码。旧的 Lean 逐行写出器固定深度为 320。对 <i>i</i> ≥ 2，它和按支号约化的写法一致当且仅当 <i>i</i> ≤ 320，故第 321 支已超出它的预算。这个阈值只针对该函数。

### 取支与换算的次序

记 <i>B</i><sub>j</sub> 为普通母项 `(0)(1^((2,2)(2)))` 的第 <i>j</i> 支。该母项与弱侧 (1,4) [等秩](Proof/R5ZCantorLiftTowerSeed.lean)。先换算母项再取支会得到不同的表。对所有 <i>j</i> ≥ 0，[严格交错定理](Proof/R5ZCantorLiftTowerSeparate.lean#L11-L33)给出

> <i>T</i><sub>j+1</sub> < <i>B</i><sub>j</sub> < <i>T</i><sub>j+2</sub>。

因此没有任何两支重合。两列都逼近同一个母项秩，且 [ρ(<i>b</i><sub>i</sub>) < <i>R</i>(<i>B</i><sub>i</sub>)](Proof/R5ZCantorLiftTowerSeparate.lean#L35-L51)。这里 ρ 是弱侧的绝对秩，<i>R</i> 是普通侧的绝对秩。

### 每一支的绝对秩

**任意 <i>i</i> ≥ 0 都有 ρ(<i>b</i><sub>i</sub>) = <i>R</i>(<i>T</i><sub>i</sub>)。** [程序定理](Proof/R5ZCantorLiftTowerExact.lean#L15-L53)同时说明，固定一侧为该列的任一项时，另一侧的任意候选与它等秩，当且仅当程序确实返回这一候选。`Tower`、`Self` 的任意正预算以及 `Tower` 的自动预算都满足这条等价式。

以第 2 支为例，弱岩浆 ω-Y 的 (1,3,10)、带提升 1-Y 的 (1,4) 和普通 `(0)(S,I)` 三者同秩。推广到每个 <i>k</i> ≥ 0，弱侧第 <i>k</i>+2 支、1-Y 的 (1,<i>k</i>+4) 和第二列有 <i>k</i>+1 个 `S` 再接一个 `I` 的普通表同秩。

证明采用 HZY 关于整数点的[正向论证](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/c661a684dab7905af3fdc3cc31ce1f1d77e7ade5/research/ordinal-comparisons-20261226/papers/y_btbms/integers.zh.md#L33-L72)和[反向论证](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/c661a684dab7905af3fdc3cc31ce1f1d77e7ade5/research/ordinal-comparisons-20261226/papers/y_btbms/integers.zh.md#L73-L131)。[原生切割](Proof/R5ZHZYCut.lean)和[山图比较](Proof/R5ZHZYMountainJoint.lean#L13-L30)给出弱侧秩不超过普通侧秩。反向先用[覆盖判据](Proof/R5ZCantorLiftTowerRank.lean#L45-L51)把问题缩到普通译表的无界多支。若反向不成立，[充分晚的每支](Proof/R5ZCantorLiftTowerChallenge.lean)都会给出一个反例模型。

在同一份初表中，先让实付域为空，解出裸段，取得[中间切点](Proof/R5ZCantorLiftTowerMiddle.lean)。按时间戳归纳证明，[换用实际价格与排程](Proof/R5ZHZYM.lean)以后，这个切点以前的读取保持一致。由[有限块递归](Proof/R5ZHZYTrace.lean)得到的表满足[实际路线](Proof/R5ZHZYRoute.lean)和[两处次序检查](Proof/R5ZHZYPanel.lean)，因而[排除反例](Proof/R5ZCantorLiftTowerEquality.lean)。

另一个词 (1,3,9) 的译表是 `(0)(S,1)`，末槽为裸槽。[已证的秩界](Proof/R5ZHZYMountainJoint.lean)为 ρ(1,3,9) ≤ <i>R</i>(`(0)(S,1)`)。上述整数点证明不覆盖这个末槽，反向界仍待证明。

对于 (1,3,9)，[两层回合秩的上确界](Proof/R5ZBareClockRank.lean#L56-L80)和[记录这些回合的良序](Proof/R5ZBareClockOrder.lean)都已精确校准到弱词的秩。要证明普通侧的反向界，还需要为无界多支构造持续插入。[每次只检验有限长](Proof/R5ZBareClockFinite.lean)时可以随长度放宽限额，[持续插入的判据](Proof/R5ZBareClockCompact.lean#L125)却要求先固定每一项的限额，再同时满足所有有限长度。

### 把提升支放回正规式

对标准输入，用两端各自的康托尔正规式读取实际出现的 ε 叶。[叶的范围](Proof/R5ZTowerMixedFamily.lean)允许三类来源任意混合，分别为下表第五行的低段、任意两位种子和弱侧 (1,4) 的基本列支，普通端取各自的对应表。第 0 支在两侧都不是 ε 不动点，它本身的整词换算已由整列定理处理。

`Tower`、`Self` 采用[自动预算或固定预算](Proof/R5ZTowerMixed.lean#L20-L47)都能给出[往返、绝对等秩和严格保序](Proof/R5ZTowerMixedGraph.lean)。实头递归预算取 2 就够，叶仅来自种子和提升列时取 1 即可。[三类同时出现的例子](Proof/R5ZTowerMixedForms.lean#L88-L95)对任意自然数参数成立。一般正规式中还有其他 ε 叶，仍需验证它们各自的换算。

### 程序能判定什么

在上述稳定头上，[两侧的严格序和互逆](Proof/R5ZTowerBasis.lean)可以沿[实际升层调用](Proof/R5ZTowerBasisTransfer.lean)延拓。第 <i>n</i> 层取 1+<i>n</i> 的实头预算即可。这个集合包含任意高的头，中间仍有空缺。

[自动预算](Proof/R5ZTowerTerm.lean)能区分本轮资源不足和所有预算都会失败。反向 `decideBT` 先核普通标准性及 `3211` 的严格界，再复查正向换算。弱侧的[标准词 (1,2,4,8)](Proof/R5ZTowerTermChecks.lean#L117-L123) 在 `Tower` 的每个预算下都会被拒绝。这界定了本版 Lean 程序的覆盖范围。未据此推断网页的行为。

## 收费转交和低接

zball [第 1.3 节](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/PROOF.md#L59-L80)给出的词 (1,3,10,11,2,5,15,24,51) 在弱侧读出实头 (4,9,24,38,79)。[实际收费](Proof/R5ZSelfReadYNative.lean)中，第 4 列发出的原价由第 5、6 列继续使用。[树的路径](Proof/R5ZSelfReadYTree.lean)依次为高接、低接、高接。[普通侧三遍](Proof/R5ZSelfPassBT.lean)和[读写包](Proof/R5ZSelfPacketBT.lean)给出普通译表 `(0)(S,I,1)`。

沿高接边计数只能得到 2。把低接边也计入以后，[树深](Proof/R5ZCantorLiftSelfDepth.lean#L13-L39)为 4。[逐行写回](Proof/R5ZCantorLiftSelfHead.lean#L22-L45)至少需要 4 步，换树使用 11 步。这两个内部预算与整词调用时给的实头递归预算分别计算。

`Self` 在[任意正预算](Proof/R5ZCantorLiftSelfRun.lean#L13-L26)下都能将这一对逐字还原，并在相同预算下[保留 `Tower` 的每次成功换算](Proof/R5ZCantorLiftSelfRun.lean#L41-L61)。`Tower` 本身[在两个方向的所有预算下都拒绝这一对](Proof/R5ZSelfTermStrict.lean#L82-L108)。这证明了可处理输入的严格扩张。[逐行的秩界](Proof/R5ZSelfPeak.lean#L17-L30)已给出弱词的绝对秩不超过普通译表的秩。对普通表的正支按零起点编号。由[局部秩关系](Proof/R5ZSelfWindowRows.lean#L61-L66)唯一确定相应的弱词 `read n`。这里用经典选择定义 `read`，还没有从普通支直接算出这个弱词。等号要求每个 <i>k</i> 对应的 `read (k+4)` 都有[规定的前缀和连续峰列](Proof/R5ZSelfWindowRun.lean#L71-L72)。[所有行通过等价于等秩，任一行失败等价于严格小于](Proof/R5ZSelfPeak.lean#L54-L59)。目前尚未证明所有项通过，也没有找到失败项。

### 怎样区分预算不足和确定拒绝

对稳定头，[`probe`](Proof/R5ZCantorLiftFrontierProbe.lean#L12-L58)先用预算 <i>n</i> 计算读树扫描出的全部子调用，再用 <i>n</i>+1 步执行父头。返回 `none` 表示尚有子调用未成功。`some none` 表示子调用已全部成功，父头在所有预算下都会拒绝。`some (some y)` 给出译像。

[在 `Self` 上](Proof/R5ZCantorLiftFrontierExample.lean#L29-L62)，要确定所有稳定头的最终结果，弱侧取 <i>n</i> = 1 足够，普通侧取 0 足够。弱实头 (4,8,13) 在零子预算下未就绪，其后始终被 `Self` 拒绝。这里尚未涉及网页的执行限额。

若前述读树、降序和比较条件成立而全域结论失败，[至少一侧的首缺头](Proof/R5ZCantorLiftFrontierDiagnostic.lean#L62)在所有足够大的预算下都会出现同一类障碍。可能是程序拒绝，也可能是[支撑来源或候选条件未满足](Proof/R5ZCantorLiftFrontierInspect.lean)。后两类还涉及数学谓词，不能只靠运行 `probe` 判定。

[实际整词的有限预算定理](Proof/R5ZCantorLiftExecution.lean)给出条件式的全域结论。若两端满足上述稳定头判据，整词正向、反向的成功图都恰是等秩关系。每份有限等秩列表都可以共用一个足够大的预算。没有对所有输入给出一个固定预算。

## 自动求值与全域问题

zball 的[稳定头分支](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/cpp/src/convert.cpp#L90-L135)读出森林，逐棵换算，再写回目标侧。遇到偶头，要压紧其弱区中的名字，递归换算压出的实头，再展开这些名字。下面区分一般求值方法与具体读写程序的覆盖范围。

### 单次求值何时结束

[下降检查](Proof/R5ZCantorLiftFrontierGuard.lean)遍历许可稳定头读出的实际子调用。每个子头都须有有限支撑，并按原编号严格小于父头。检查失败时拒绝本次读取。如果原来的读口已满足下降条件，[加检查前后两台机器相同](Proof/R5ZCantorLiftFrontierSafe.lean#L19-L36)。

[实头求值](Proof/R5ZTermGeneral.lean)从零开始寻找第一个足以遍历调用树的预算。下降证明保证在许可头上能找到这个数，即使最终结果是拒绝。[整词求值](Proof/R5ZTermOuter.lean)汇总每个实际请求的预算。普通侧先检查标准性及严格界，再把候选弱词的正向复查也算进预算。在[加检查的程序](Proof/R5ZCantorLiftAutomatic.lean#L31-L48)中，弱侧自动接受恰好等价于某个有限预算能成功。普通侧还要求输入属于指定严格初段。

### 怎样检验一对输入

[`pair`](Proof/R5ZCantorLiftFrontierDirect.lean#L16-L35)的两个参数可以是任意原始弱头和普通头。它分别检查许可稳定头能否得到实头、支撑是否逐项对应，再比较相反方向两次成功输出的严格序及相等关系。两个输入无须事先配对。按[精确判据](Proof/R5ZCantorLiftFrontierDirect.lean#L55-L69)，所有输入对都通过，当且仅当原程序满足下降条件和稳定头规格。由此[推出整词双向等秩](Proof/R5ZCantorLiftAutomatic.lean#L50-L55)仍要证明这个全称前提。每个检查都能在有限步内完成，抽查有限多对不能消去全称量词。

### 两个已核对的递归分支

下表用一基父号，<i>n</i> 是任意自然数。末列列出双向成功需要的最小实头预算，分别对应 <i>n</i> = 0 和 <i>n</i> &gt; 0。预算只计递归层数。

| 弱词 | 普通表 | 最小预算 |
|---|---|---|
| (1,2,4,8) 后接 <i>n</i> 个 13 | (0)(1,1,1) 后接 <i>n</i> 列 (2,2) | [1，2](Proof/R5ZCantorLiftEvenFamily.lean#L31-L42) |
| (1,2,4,8,13,20) 后接 <i>n</i> 个 28 | (0)(1,1,1)(2,2)(3,3,3) 后接 <i>n</i> 列 (4,4) | [2，3](Proof/R5ZCantorLiftDeepRun.lean#L34-L61) |

第一行同时处理 <i>n</i> 个同层孩子。第二行[直接调用一次](Proof/R5ZCantorLiftDeepRun.lean#L12-L23)，被调用者恰好是第一行的实头。两行均在 (1,3) 以下。绝对秩分别由[第一行](Proof/R5ZEvenLow.lean)和[第二行](Proof/R5ZNestRank.lean)的原生父号表计算。[自动程序的等秩定理](Proof/R5ZCantorLiftDeepAutomatic.lean#L27-L45)允许固定其中一端，另一端取任意候选。

这里的 [`Deep`](Proof/R5ZCantorLiftDeepPort.lean#L20-L33) 按优先次序组合多个受限的读写分支。它[保留旧版的成功计算](Proof/R5ZCantorLiftDeepAutomatic.lean#L18-L31)。旧版拒绝第二行的整族输入，反映其读写覆盖范围。zball 的通用森林读写、物理三遍与完整收费反演仍需独立证明。

## 已证明的五个严格初段

一次双裸字母换算允许先把字母拆成树。限制整枚字母和限制树上的每个实头，得到的范围不同。

| 程序 | 精确定义域 | 主要定理 |
|---|---|---|
| `Queries.first` | 两侧秩严格小于 ε<sub>ω</sub> 的标准项 | [与有限下标程序相同](Proof/R5ZCantorQueryFirst.lean#L102)，[等秩图](Proof/R5ZCantorLabels.lean) |
| `Queries.Seven.program` | 标准弱词严格小于 (1,2,4,7)，普通标准表严格小于 `[[],00,11]` | [正向、反向、接受判据与保序](Proof/R5ZCantorSevenDomain.lean#L21-L66) |
| `R5ZSiteTwo.program` | 标准弱词严格小于 (1,2,4,7,7)，普通标准表严格小于 `[[],00,11,11]` | [两方向、接受判据和严格序](Proof/R5ZSiteTwo.lean#L92-L165) |
| `R5ZSiteRun.program` | 弱词严格小于 (1,2,4,7,8)，普通表严格小于 `[[],00,11,2]` | [任意非负次重复 7](Proof/R5ZSiteRunProgram.lean#L38) |
| `R5ZSiteRun.Plus.program` | 弱词严格小于 (1,2,4,7,8,7)，普通表严格小于 `[[],00,11,2,11]` | [加入首个族外实头](Proof/R5ZSiteRun.lean#L56) |

这里 `00` 和 `11` 分别表示父号为 0 和 1 的双裸列，`2` 是父号为 2 的单裸列，按 Lean 的零基编号。各行均限标准输入。第二行的两个端点由[独立字面证书](Proof/R5ZCantorSeventh.lean#L14-L18)配对，均被 `Seven.program` [拒绝](Proof/R5ZCantorSevenGraph.lean)。只允许最小实头仍可有[任意高的树](Proof/R5ZSiteMin.lean)。例如 (1,2,4,5) 已被第二个程序接受，它的秩[恰为 ε<sub>ω</sub>](Proof/R5ZCantorSevenLimit.lean#L72-L98)。

在[完成构建](BUILD.md)后，可将以下内容保存为 `Example.lean`，用 `LEAN_PATH="$PWD/.build/proof:$PWD/.build/upstream:$LIBS" lean Example.lean` 运行。

```lean
import R5ZCantorLiftTowerExact
import R5ZSelfTermStrict
import R5ZCantorLiftFrontierExample
import R5ZTowerMixedForms
import R5ZCantorLiftDeepAutomatic
import R5ZYLiftPosition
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

open R5Z.Cantor.Queries.LiftRun.Line

def seedRound (x : List Nat) := (ordinaryOf x).bind weakOf

#eval seedRound [1,3]
#eval seedRound [1,4]
#eval seedRound [1,16]
#eval seedRound [1,5,2,6]
#eval [[1,3,9],[1,3,10]].map weak.blocks
#eval [[4,9,23],[4,9,24]].map (fun x => (R5ZStableScanY.read x).isNone)

open R5Z.Cantor.Queries.LiftRun.Full

def fullRound (x : List Nat) := (toOrdinary 1 x).bind (toWeak 1)

#eval fullRound [1,3,9]
#eval fullRound [1,3,10]
#eval fullRound [1,4]
#eval fullRound [1,3,10,37]

def towerRound (x : List Nat) :=
  (LiftRun.Tower.toOrdinary 1 x).bind (LiftRun.Tower.toWeak 1)

#eval towerRound [1,3,10,37]
#eval towerRound [1,3,10,37,151]
#eval R5ZTowerTerm.decideBT (LiftRun.Tower.output 3)
#eval R5ZTowerTerm.decideY [1,2,4,8] |>.isNone

#eval towerRound R5ZSelfReadY.original
#eval (LiftRun.Self.toOrdinary 1 R5ZSelfReadY.original).bind (LiftRun.Self.toWeak 1)
#eval (R5ZSelfTerm.decideBT R5ZSelfPassBT.B₀).bind R5ZSelfTerm.decideY == some R5ZSelfPassBT.B₀

example (i : Nat) : R5Translator.EqualRank (R5ZYLiftPosition.b i) (LiftRun.Tower.output i) :=
  LiftRun.Tower.equal_all i

open LiftRun.Frontier.Example
#eval (List.range 4).map fun n => (fromY n R5ZStableScanY.sample).map Option.isSome
#eval (fromY 0 R5ZSelfReadY.w).bind fun x => x.bind fun v => (fromB 0 v).join
#check R5ZTowerMixed.triple_run

open LiftRun
#eval Frontier.Decide.pair Self.yPort Self.bPort [4,8,13] .empty
#eval Frontier.Decide.pair Deep.yRead Deep.bRead (Deep.letterY 0) (Deep.letterB 1)
#eval (Deep.decideY [1,2,4,8,13,20,28]).bind Deep.decideBT

example (n : Nat) (t : BTBMS.Forest) :
    Deep.decideY (Deep.input n) = some t ↔ R5Translator.EqualRank (Deep.input n) t :=
  (Deep.automatic n [] t).1
```

前两项返回含原词的 `some`，第三项返回 `none`。[最小实头上的一致性](Proof/R5ZCantorSevenHead.lean)还保证，任何一对在两端最小实头上给出正确值的头程序，接入同一外层后都会在第二个初段上得到相同答案。

`liftRound` 执行两侧的升层程序，碰到需要单独解析的稳定头便返回 `none`。前三次调用展示了两枚旧端点及后继项的往返。第四次输入 (1,2,4,8) 时触发了这个人为选定的停止条件。

`seedRound` 的四项均返回含原词的 `some`。接下来两项分别列出两个子项的字母和简单收费读树器的停止标记 `[true, true]`。

`fullRound` 前三项返回含原词的 `some`。第 3 支 (1,3,10,37) 需要同一列中的两个 `S`，这个分支返回 `none`。`towerRound` 对第 3、4 支都能恢复原词。随后用自动预算从第 3 支的译表读回 (1,3,10,37)。对 (1,2,4,8) 的拒绝检查返回 `true`。

收费转交例在 `towerRound` 下返回 `none`，在 `Self` 下返回含原词的 `some`。最后从普通表出发，用自动预算核对往返，结果为 `true`。`example` 检查任意支号的等秩定理。

`fromY` 开头的两个计算分别得到 `[none, some false, some false, some false]` 和 `some [4, 9, 24, 38, 79]`。前一个例子只显示是否有译像，保留了调用未就绪的标记。后一个例子恢复收费转交的实头。`#check` 展示三类叶混用的参数化定理。

末尾三个计算依次给出 `false`、`true` 和 `some [1, 2, 4, 8, 13, 20, 28]`。第一个检查找到 `Self` 的拒绝例。第二个检查的两端来自不同支号，比较通过只说明这一对符合判据。最后的 `example` 检查含任意多个 28 的自动正向换算。

## 真实升层保证覆盖到哪里

设 α 是第三行端点 (1,2,4,7,7) 的秩，β 是严格大于 α 的最小 ε 数。[前两枚实头的准确程序](Proof/R5ZSiteTwo.lean#L75-L83)拒绝第三行的端点。[实际递归程序](Proof/R5ZCantorLiftNative.lean)对任意稳定头解析器都能处理这个端点及其下方所有标准项。更强地，两端秩严格小于 β 时，`nextY` 和 `nextB` 给出[精确等秩关系](Proof/R5ZCantorLiftNext.lean#L40-L47)，`roundY`、`roundB` 和 `ordered` 给出[成功、双向还原及严格保序](Proof/R5ZCantorLiftNext.lean#L48-L69)。β 是保证覆盖的下界，尚未确定该递归程序的完整定义域。

证明用到任意正规式的 ε 叶均不超过整项的秩。整项低于 β 时，每枚 ε 叶的秩至多为 α，因而每个字母都落在已证明的[前三枚实头树](Proof/R5ZCantorLiftTriple.lean)中。实头 [(4)](Proof/R5ZCantorLiftFirst.lean)、[(4,7)](Proof/R5ZCantorLiftSecond.lean) 和 [(4,7,7)](Proof/R5ZCantorLiftThird.lean) 都能在升层中处理，整个计算无需调用稳定头解析器。

这个保证还可继续扩大。[第五行端点以下](Proof/R5ZSiteRun.lean#L19-L39)的双向换算对任意稳定头解析器成立。[逐次扩张](Proof/R5ZSiteSweepPlus.lean#L58)还给出无限递进的实头序列。[共同序号](Proof/R5ZSiteSweepRank.lean#L51)在两侧实头中取值遍历 ε<sub>0</sub> 以下。这是实头段内的序号，和输入原词的绝对秩要分开。

## 从实头到标准输入

[双裸词判据](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/PROOF.md#L162-L227)要求字母有序、每一枚字母可用、支撑中每个 ε 叶的编码都严格小于整词。Lean 在[弱侧](Proof/R5ZYFirst.lean)和[普通侧](Proof/R5ZBTFirst.lean)证明了精确反读条件。[树的支撑和反向挂接](Proof/R5ZCantorSiteNative.lean)将整枚字母换算落实到实头和普通尾。共同表中的临时编号只需保持比较。回到原生项后，[双向的秩支配与单向还原](Proof/R5ZCantorQueryInverse.lean)才给出绝对等秩。

[外层递归的路径界](Proof/R5ZCantorQueryPath.lean#L14-L55)来自每次实际支撑调用时最大字母重量的严格下降。弱侧用词长，普通侧用展开扫描长度。两侧都可取最大重量加一作为预算。[普通实头的升层递归](Proof/R5ZCantorClimbBT.lean#L20-L32)允许上层表示变长，改用可见列的权重和末位修正，直到遇见稳定头或没有子调用。弱侧用去掉普通区后保留的长度和末位标记。[两侧的下降定理](Proof/R5ZCantorLiftClimb.lean#L19-L68)证明非稳定实头的所有递归调用严格变小、有限下标保持，升层后在原侧反装一定恢复原头。换侧后的反装使用两侧的像判据，见[弱侧](Proof/R5ZLiftJointY.lean)、[普通侧](Proof/R5ZLiftJointBT.lean)和[目标原像的构造](Proof/R5ZCantorLiftLand.lean)。[弱侧无高名的例子](Proof/R5ZRaiseImageY.lean#L58)说明单独压名和共用名表时必须区分下标缺口。直接读有限下标时还要核实调用域，[同后缀的两个输入](Proof/R5ZCantorGuard.lean#L46)说明其必要性。

[全词首败的收费定理](Proof/R5ZFeeActiveJoint.lean)涉及首次越界的位置。仅从第 2 列起检查越界时，即使满足对应的五项局部条件，[反例](Proof/R5ZFeeRelativeReject.lean#L28)也排除了将原结论逐字推广的做法。相关的[标准 ε 输入](Proof/R5ZFeeRelativeInput.lean#L58)能读回原词。这个反例限定了辅助引理的适用范围，尚未发现由此导致的标准输入错译。

## 独立对照和链的边界

Phyrion 的[普通侧和 1-Y 的闭段对应](https://github.com/Phyrion1343/TBMS-1Y-Lean/blob/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/README.md#L13-L21)与[标准化到弱 ω-Y](https://github.com/Phyrion1343/1Y-OmegaY-Normalization-Lean/blob/9f424b41abc55520f2f99bd2564f9bcb27d81f40/README.md#L20-L41)给出另一条计算路径。由此所得的 [`R5Low.run`](Proof/R5ZLowEndpoint.lean#L14-L47)包括普通 `311` 这个端点。另有[四位词](Proof/R5ZCantorWindow.lean#L32-L48) (1,<i>k</i>+3,2,<i>j</i>+5)，其中 <i>j</i>、<i>k</i> 为自然数。成为标准弱词的充要条件是 <i>j</i> ≤ <i>k</i>，其[普通像及双向换算](Proof/R5ZCantorWindow.lean#L82-L94)有直接公式。[78 对短表证书](Proof/R5ZCantorSamples.lean)同时检查字面输出与原生秩。

对于[正纯链捷径](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/PROOF.md#L1551-L1595)，[九位词和普通基本列](Proof/R5ZChainRank.lean)已证交错和共尾。八位前缀 <i>Z</i> = (1,3,8,9,2,5,13,21) 满足 [ρ(<i>Z</i>) ≤ <i>R</i>(<i>C</i>[4]) < <i>R</i>(<i>C</i>)](Proof/R5ZChainNested.lean#L44-L52)。这里 <i>C</i> 是 HZY 在[叶段](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/c661a684dab7905af3fdc3cc31ce1f1d77e7ade5/research/ordinal-comparisons-20261226/papers/iblp/leaf.md)和[分支](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/c661a684dab7905af3fdc3cc31ce1f1d77e7ade5/research/ordinal-comparisons-20261226/papers/iblp/arms.md)论证中使用的普通表。两套 Y 规则的引理通过[共同初段](Proof/R5ZChainHZYShared.lean)接入。接上 23 后的界以及接上 25 后与 `32110` 的等秩仍待证明。

本版的 Lean 定理针对有限词、有限森林和自然数上的算法。没有验证浏览器资源限制、C++ 到 WebAssembly 的编译或网页二进制的执行语义。
