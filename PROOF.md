# 无提取弱岩浆 ω-Y 的全序型为何等于普通 BTBMS 的 3211 秩

从普通 BTBMS 的 `seed 3` 出发，依次按 2,1,1 展开，得到标准式 <i>p</i>。记 <i>I</i> 为所有严格小于 <i>p</i> 的标准式，按森林语法序排列。记 <i>W</i> 为无提取弱岩浆 ω-Y 从**全部种子**生成的数列按字典序排列的序型。

主定理 [`R5WEquality.endpoint`](Proof/R5WEquality.lean#L10) 证明 <i>I</i> 是良序，并给出以下等式和序同构。

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/proof-01-dark.svg">
    <img alt="W = ot(I) = :ρ_B(3211), (GeneratedExpr,Before) ≅ I." src="equations/proof-01-light.svg">
  </picture>
</p>

[`expand3211`](Proof/R5WEquality.lean#L24) 将这条展开路径的终点认定为 `R4Validity.read WeakE.stack`。[`Cut`、`below`](Proof/R5WReselectReviewStd.lean#L12) 限制 `BTBMS.Std.lt` 到 <i>I</i>，[`rho3211`](Proof/R5WReselectReviewStd.lean#L48) 取这个严格初段自身的序型。端点 <i>p</i> 不计入其中。可以分别调用 [`wellOrder`](Proof/R5WEquality.lean#L18)、[`equality`](Proof/R5WEquality.lean#L20) 和由经典选择取得的 [`iso`](Proof/R5WEquality.lean#L22)。此处的同构保持并反映严格序，证明没有给出保持基本列的算法。

**逐点保秩。** [`R5WEqualityAudit.ranks`](Proof/R5WEqualityAudit.lean#L138) 给出一个同构 <i>e</i>，对每个弱侧生成式 <i>s</i> 都有

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/proof-02-dark.svg">
    <img alt="rk_I(e(s)) = rk_(Lex)(s)." src="equations/proof-02-light.svg">
  </picture>
</p>

两边的秩都是该点严格前驱的序型。要同时核对原始生成域、展开路径和全部标准前驱，可从 [`R5WEqualityAudit.original`](Proof/R5WEqualityAudit.lean#L152) 读起。第 1、2 节解释两端的对象和双向比较，第 3 至 5 节说明反向比较所需的模型内归纳，第 6 节给出交叉核对及结论边界。

## 1　原始对象与地址

* [弱侧动力学 `seed`、`Generated`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OmegaY/Expansion/LegalDynamics.lean#L200) 从任意 &#91;1,<i>D</i> + 2&#93; 经有限路径生成，含种子本身。[`next_run`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OmegaY/Expansion/LegalDynamics.lean#L22) 将每步接到 [`expand`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OmegaY/Expansion/Build.lean#L268) 从展开山图读取的底值列。[`Lex`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OmegaY/Expansion/LegalDynamics.lean#L45) 用数列字典序。[`Before`、`generated_order`、`omegaType`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/OmegaPTO/Native.lean#L10) 取这个生成域上的良序及其全序型 <i>W</i>。同文件 `rho` 是弱侧单点秩，<i>b</i><sub><i>D</i></sub> = ρ(root <i>D</i>)。
* [普通侧 `IsStd`](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Expansion.lean#L245) 从任意 `seed m` 经有限次有定义的 `expand` 闭包生成。[`Std.lt`](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Statement.lean#L30) 限制森林语法序。[`path3211`](Proof/R5WReselectReviewStd.lean#L18) 用父号从零起算的 `BTBMS.expand` 核实从 `seed 3` 依次按 2,1,1 展开得到 <i>p</i>.val，首位 3 是种子指标。证明先用 [`cap_step`](Proof/R4ValiditySegment.lean#L21)，再经 [`fs_eq`](Proof/R4ValidityFS.lean#L63) 和编码单射性 [`enc_injective`](Proof/R4ValidityCode.lean#L95) 认出终点。该路径给出一个确切地址，未断言唯一性。
* 一基编码中，[`checkF`、`expandF`、`Fn_lt_succ`、`Fn_lt_F`](Proof/StackE.lean#L21) 给出 <i>F</i> =  `(0)(1^(2,2)(3))`，<i>F</i><sub><i>n</i></sub> = <i>F</i>&#91;<i>n</i>&#93; 的内层是 <i>n</i> + 1 个 `(2,2)`，<i>F</i><sub><i>n</i></sub> &lt; <i>F</i><sub><i>n</i>+1</sub> &lt; <i>F</i>。[`Segment`、`stack`、`layer`](Proof/WeakWindow.lean#L10) 把这些式放入截至辅助点 <i>E</i> 的生成闭段，<i>E</i> 的一基写法为 `(0)(1^(2,2)(3,2)(4))`，见 [`checkE`](Proof/WeakE.lean#L18)。记其中  &lt; <i>F</i> 的部分为 <i>J</i>， ≤ <i>F</i><sub><i>n</i></sub> 的部分为 <i>J</i><sub><i>n</i></sub>。[`CertificateBridge.cofinal`](Proof/CertificateBridge.lean#L11) 由实际展开共尾性得 ∀<i>x</i> ∈ <i>J</i> ∃<i>n</i>  <i>x</i> ∈ <i>J</i><sub><i>n</i></sub>，此时尚未使用良序。
* [`R4Validity.initial`](Proof/R4ValiditySegment.lean#L63) 保序、反映序且像向下封闭。故任意标准式 <i>y</i> &lt; <i>p</i> 有原像 <i>x</i>，并且 <i>x</i> &lt; <i>F</i>。[`translate`](Proof/R5WReselectReviewStd.lean#L36) 据此得 <i>J</i> ≅ <i>I</i>，覆盖所有标准前驱。

## 2　两个方向如何相遇

**正向 <i>W</i> ≤ ot(<i>J</i>)。** 先暂用下段将证明的 <i>J</i> 良序。[`R4Cut.simulation`](Proof/R4Cut.lean#L37) 把弱侧种子标在某个 <i>x</i><sub><i>D</i></sub> &lt; <i>F</i><sub><i>D</i></sub> 上。[`Label`、`lower`](Proof/CoverWindow.lean#L194) 记录键维数及图的覆盖。每个带标非空弱式的每个孩子都能改标到更小普通式，分别用删尾或正次数切割。限制到 <i>J</i> 后仍有此性质。[`Labeling.bound`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/OmegaPTO/Bounds.lean#L17) 对目标作良基归纳，借孩子秩的后继共尾性给 <i>b</i><sub><i>D</i></sub> ≤ rk<sub><i>J</i></sub>(<i>x</i><sub><i>D</i></sub>) &lt; ot(<i>J</i>)。[`R5Local.forward`](Proof/R5Local.lean#L24) 以 [`seeds_cofinal`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/OmegaPTO/Native.lean#L78) 取 <i>D</i> = <i>n</i> + 1 的上确界，只得非严格号。

**反向先建良序，再比较秩。** 对每个外部自然数 <i>n</i>，第 3 至 5 节构造对应外部指标 <i>i</i> = <i>n</i> + 1 的可判定呈示 <i>P</i>，使之满足 [`ValidOrder i P`](Proof/R4Reverse.lean#L11)。这要求每个指定模型都验证声明域上的严格全序和归纳。层顶 <i>F</i><sub><i>n</i></sub> 有标号。若 <i>x</i> 已有标号，则每次展开 `Raw.Step y x` 都能给 <i>y</i> 配上严格更小的 <i>P</i> 标号。

1. [`Steps.embedding`](Proof/R5Local.lean#L46) 用 <i>P</i> 的良序先证带标号点对原生步可及。[`R4Validity.reachable`](Proof/R4ValidityCofinal.lean#L12) 遂把任意更小生成式落实为非空步路径。沿路径降标，每点取可用标号的最小者，得 <i>J</i><sub><i>n</i></sub> ↪ <i>P</i>。
2. [`Decoder.covers`、`cofinal`、`iso_cofinal`](Proof/R5WCodeCofinal.lean#L19) 实际只要求无界多层。各 <i>J</i><sub><i>n</i></sub> 向下封闭，故每个 <i>x</i> ∈ <i>J</i> 可在包含它的某一良序闭段内取得可及性，见 [`localWO`](Proof/R5Local.lean#L115)。各层的嵌入无须相容。
3. 任取 α &lt; ot(<i>J</i>) 并取秩为 α 的 <i>x</i>。包含 <i>x</i> 的闭段不改变其前驱，故

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/proof-03-dark.svg">
    <img alt="α = rk_(J_n)(x) &lt; ot(J_n) ≤ P.otp ≤ Original.pto(i) &lt; W." src="equations/proof-03-light.svg">
  </picture>
</p>

最后两步用 [`proves_of_valid`](Proof/R4Reverse.lean#L17) 从各模型有效性经完备性得到可证性，再用 [`Original.rank_le`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/Gap/CofinalRows.lean#L62) 和无条件的 [`Original.strict_upper`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/Gap/Exact.lean#L57)。于是 ot(<i>J</i>) ≤ <i>W</i>。[`local_eq`](Proof/R5Local.lean#L129) 合并两向，`Ordinal.type_eq.mp` 给 <i>J</i> ≅ Before。[`from_iso`](Proof/R5WReselectReviewStd.lean#L58) 取逆再接 `translate`，由弱侧拉回 <i>I</i> 的良序并给出等式。

## 3　为何可在所有指定模型中使用同一呈示

**标准历史。** [`read`、`positive_iff`、`Spec.extend`](Proof/R5WCodePath.lean#L15) 用码 0 表示层顶 <i>F</i><sub><i>n</i></sub>，正码记录非空展开脚本和终点检查见证。先比读出的词，同词再比自然数码。[`check_iff`、`total_check`](Proof/R5WCodeLocal.lean#L155) 在每个真实严格后代上给出行表和局部条件、界的见证，故实际一步总能续标。[`reject_top`](Proof/R5WCodeLocal.lean#L168) 证明层顶通不过这项检查，故用 0 单列。

**固定程序。** [`join`](Proof/R5WReselectReviewJoin.lean#L30) 取层函数为恒等。先取 <i>B</i> = base <i>n</i>，再取 <i>q</i> = (check <i>B</i>) ∧ unitCheck <i>n</i>、<i>D</i> = extend <i>q</i>。由 [`joint`](Proof/R5WCrossJoinJoint.lean#L27) 和 [`extended`、`compare_eq`](Proof/R5WReselectReviewProgram.lean#L20) 同时有 `Certified`、`D.Linear`、`verify D q` 和 <i>D</i>.compare = <i>B</i>.compare。此后才量化任意类型 <i>U</i>、关系族 <i>V</i>:ℕ → <i>U</i> → <i>U</i> → Prop 和 <i>M</i>:Thin.Model true (<i>n</i> + 1) <i>V</i>，包括数域从外部看非标准的模型。按 [`Thin.Model`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/Gap/Thin.lean#L20) 的定义，外部指标 <i>i</i> = <i>n</i> + 1 对应 [`Universe`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/Gap/Theory.lean#L107) 的维数 <i>i</i> + 1 = <i>n</i> + 2，`true` 启用覆盖条件。

* [`Decoder`、`link`](Proof/R5WCodeProject.lean#L16) 的输出、验史、词检查、比较程序有 [`Built.bounded`、`BitTest.bounded`](Proof/R5KProgramCompiler.lean#L32) 的语法保证。[`NoSearch`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/PairPTO/PrimitiveIndex.lean#L9) 排除 `rfind'`。`Linked` 在每个 `RawModel` 中验证域和关系程序的组合等式。外部 [`seek`](Proof/R5WCodeSearch.lean#L13) 确实用 `Nat.rfind` 找最小历史码，`covers` 还给其定义域结论，`cofinal` 只取步标号和有效性。
* [`Certified.vertex`、`Certified.edge`](Proof/R5WInternalSeal.lean#L57) 从通过检查的顶点还原内部数组条件、非零历史和 [`Earlier`](Proof/R5WInternalMeaning.lean#L16) 比较。后者以模型允许的二元关系对两重首差规则的闭包刻画。[`Extra`、`Checked`、`Verified`](Proof/R5WHistorySeal.lean#L14) 要求附加检查有程序且在标准真后代上成立，并在每条通过的非零历史的所有内部步上落实。这个解释覆盖非标准输入，不能仅凭标准计算相同就替换程序。

**从词降列到归纳。** 令 <i>L</i><sub><i>M</i></sub> 为 [`lower`](Proof/R5WCodeStrict.lean#L17)，只在通过词检查且有非零历史的顶点之间作严格比较。[`D.SafeWords (n+1)`](Proof/R5WCodeStrict.lean#L36) 排除每个上述模型中的单个 [`Reals`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/Gap/Reduct.lean#L26) 对象编码的 [`Descent.Path`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/Gap/Descent.lean#L67)，即在每个内部数处有唯一值、后继值严格下降。这里不量化任意外部序列。

若历史域归纳失败，[`Decoder.project`](Proof/R5WCodeStrict.lean#L44) 在每个有反例的词纤维中取最小非零反例码。渐进性保证有更小反例，最小性排除了只在同词内降码，故可用内部轨道得到一条实数编码的严格词降列。这样 `SafeWords` 给出域上归纳。[`protect`、`linear`](Proof/R5WCodeGuard.lean#L48) 的有限检查保证严格全序，[`Decoder.models`](Proof/R5WCodeCofinal.lean#L12) 将归纳限制到受检域。再由 [`Standard.placement`](Proof/R5WCodeModel.lean#L191)、[`standard_wf`、`AllModels.wo`](Proof/R5WCodeSound.lean#L22) 把归纳读回含全体标准子集的情形，得到外部良序，才封装成 [`Programs.order`](Proof/R5WCodeOrder.lean#L79)。

## 4　排除词降列的关键是重新选择

反设有这样一个实数。[`R5WReselect.safe`](Proof/R5WReselect.lean#L23) 在同维命名扩张中调用 [`from_real`](Proof/R5WModelReviewModel.lean#L89)。这里的[旧部 `Old`、`part`](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/Gap/Outer.lean#L114) 是由 <i>V</i>(9,<i>x</i>,<i>x</i>) 划出的子域及其限制关系。先读出实数所编码的函数 <i>f</i>。若旧部顶点集和比较图满足最小元原理，秩坍缩后 <i>f</i> 的秩值集将有最小元，与严格下降矛盾。于是取无最小元的旧集，在其中迭代重建严格降列 <i>d</i>，见 [`refute_min`、`rebuild`](Proof/R5WSeedOld.lean#L49) 和 [`old_words`](Proof/R5WSeedOld.lean#L121)。[`Admissible`](Proof/R5WDescentNames.lean#L18) 要求整列由一个旧部图表示。证明不要求 <i>d</i> = <i>f</i>，也未把所有实数都算作旧部对象。[`Book`、`histories`](Proof/R5WHistoryGraphs.lean#L72) 为各 <i>d</i><sub><i>i</i></sub> 取最小通过历史 <i>t</i><sub><i>i</i></sub>，记录每个内部时刻的状态和检查。[`request`](Proof/R5WReselectRequest.lean#L114) 以 [`same_history`](Proof/R5WJoinBook.lean#L23) 保持同一 <i>d</i>,<i>t</i> 和认证测试。

**怎样选择记录。** 沿着对词的扫描，每个切分位置（简称“切”）对应一张表。表中每条记录有名字、比较键和大小。[`candidate`、`bad`、`leastBad`](Proof/R4ForestFiber.lean#L29) 分别定义同名、键严格下降的可容许列，能作这种列首项的记录，以及有此类列的最小名字。[`Best.min`](Proof/R4Forest.lean#L40) 在位置 <i>i</i> 比较同名的所有坏首项 <i>t</i>，条件是其键低于每个 <i>j</i> &lt; <i>i</i> 的已选键。所选项优先秩不大于每个这样的 <i>t</i>。[`Ranking.rank`](Proof/R5WDescentFusion.lean#L114) 按大小再按消歧码排序。因此若 <i>z</i> 已 `selected`，同名 <i>x</i> 的键和大小都严格小于 <i>z</i>，则 <i>x</i> 不可能是坏首项。定价和末切传播都会用到这条替换引理 [`replacement`](Proof/R4ForestFiber.lean#L42)。

**为何要重选。** [闭记录 `Closed`](Proof/R5WBlocksPath.lean#L13) 指向源词外层或附高内的空列、或仅含一个空附高项的列。对地址 <i>z</i>，[`weight`、`column_step`、`head_step`](Proof/R5WCrossSizeWeight.lean#L45) 计所在层自本列起的整个后缀，每列一单位，每个头再加一及其附高的全部重量。由 [`below`](Proof/R5WCrossSizePath.lean#L52)，在源词满足 [`Physical`](Proof/R5WInternalPhysical.lean#L22) 条件时，[`Below z y`](Proof/R5WCrossStepPath.lean#L31) 所许可的同层后移或进入附高都使 <i>w</i>(<i>y</i>) &lt; <i>w</i>(<i>z</i>)。

[`input`](Proof/R5WCrossSizeFirst.lean#L50) 先以 [`reprice`、`rank_at`](Proof/R5WCrossSizeRank.lean#L22) 的重量重定大小，`rerank` 后才用 [`first_bad`](Proof/R5WSeed.lean#L136) 选出闭池最优母列 <i>u</i>，由其孩子得到零名候选。[`origin`](Proof/R5WCrossStepRecord.lean#L69) 允许通过检查的跨层步。[`Chosen`、`first`](Proof/R5WCrossSize.lean#L77) 在扩充的首表上以同一重量规则选零名最优列，保证首切实际选中的记录满足 `selected`。旧表的最优性没有被直接搬用。零名 ↑0 与耗尽标记 ⊥ 不同。

**由预执行到价格表。** 对每槽 <i>i</i> ∈ Fin(<i>n</i> + 1)，[`Order.blocks`、`Order.actual`](Proof/R5WReselectActual.lean#L27) 将实际使用的字母分成行，验证行内弱降和跨行首差。每格都能找到一个键与大小同时严格更大的见证，闭格的见证来自 <i>u</i>，开格的见证来自首切选中的同名记录。[`Blocks.bound`、`Blocks.stop`](Proof/R5WGoodPartPaid.lean#L21) 在这些字母上证明两件事。对每个这样的字母 <i>c</i>，有一个旧部集合包含所有不大于 <i>c</i> 的在用字母的编码。这些字母也不可能组成可容许的严格降列。否则按首差抽出同标签的格降列，首格与其见证违反 `replacement`。[`shelf`、`archive`](Proof/R5WGoodPartOrder.lean#L50) 因而能对各槽的尾行建立局部序并定价。[`Request.priced`](Proof/R5WReselectPrice.lean#L65) 汇成 `PriceData`，仍用本请求的字母编码，得到 [`Order.prices`](Proof/R5WReselectActual.lean#L84)。

## 5　同一次执行中的两个全称命题

核对 [`SendProof`、`BodyProof`](Proof/R5WReselectReviewJoin.lean#L15) 时要保留隐式的 ∀<i>n</i>。以下 `query` 均指 `R5WCrossJoin.query`。对每个 <i>V</i>,<i>M</i>，在 `numOrder M.toHeadData` 下量化任意 `Zero (Num V)` 实例和 <i>R</i>:RawModel (Tests V)。请求 <i>X</i> 的算术解释为 <i>R</i>.toRaw，并携带反设降列和上述证书。两项都对每份 δ:<i>X</i>.PriceData 成立。记 <i>T</i><sub><i>e</i></sub> 为 [`Paid.setup`](Proof/R5WReselectFull.lean#L20) 在 [`execute`](Proof/R5WRegister.lean#L17) 选定的五行登记图上第 <i>e</i> 切的实际表，末切记为 <i>l</i>。[`inter`、`request`](Proof/R5WRegisterEquations.lean#L114) 表明，非首切的成员恰为此前各切都实选的记录，保留某名也要求此前一直保留。两项的逐字签名见 [`Paid.Last`](Proof/R5WReselectLast.lean#L49)。

**降名发送者。** [`Paid.sendProof`](Proof/R5WReselectSend.lean#L104) 对任意同层 <i>B</i>,<i>D</i>、任意尾检查 <i>Q</i>，在 <i>D</i>.compare = <i>B</i>.compare 下适用于检查为 `query D ((check B).and Q)` 的所有请求。对每个末切仍保留的 <i>a</i>、任意相邻两切 <i>u</i> &lt; <i>e</i>、任意在 <i>u</i> 实选且名为 ↑<i>a</i> 的 <i>x</i>，若

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/proof-04-dark.svg">
    <img alt="∃b  [leastBad(T_e,b) ∧ b ≤ name_e(x)], name_e(x) &lt; ↑a," src="equations/proof-04-light.svg">
  </picture>
</p>

则存在**同一个**在 <i>e</i> 实选的 <i>z</i>，满足

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/proof-05-dark.svg">
    <img alt="name_e(z) = name_e(x), key_e(x) &lt; key_e(z), size_e(x) &lt; size_e(z)." src="equations/proof-05-light.svg">
  </picture>
</p>

[`congruent`、`actual`、`send`](Proof/R5WReselectSend.lean#L39) 从验史末项投影出 [`Check`](Proof/R5WReselectSendCheck.lean#L48)，用比较程序相等改写。标准有效性见 [`test_std`](Proof/R5WReselectSendStandard.lean#L97)。检查只扫描有界的历史码和参数。给定具体一对地址，[`Frame.bill`](Proof/R5WReselectSendFrame.lean#L65) 借[严格降列的数码无界性 `unbounded`](Proof/R5WMixedRowsUnbounded.lean#L33) 取足以覆盖历史和参数的内部界。[`Drop.find`](Proof/R5WChangesSender.lean#L62) 沿回复链找出实际选中且出口相同的记录，若未命中还可前推，违背所取位置的最小性。[`strict`](Proof/R5WReselectSendKey.lean#L45) 用游标对齐及抬高后的整块比较证明键界，用 `Below` 证明重量界。

**末切读回。** [`Paid.body`](Proof/R5WReselectBody.lean#L24) 对任意同层 <i>D</i>,<i>Q</i> 和使用 `query D Q` 的请求成立。对**每个** <i>a</i>,<i>r</i>，若 <i>a</i> 保留至 <i>l</i> 且 [`Issued a r`](Proof/R5WDescentNames.lean#L94)，就存在一份 [`R5WRead.Body`](Proof/R5WReadBody.lean#L39)，连接首切、末切和闭池。母域精确为 {<i>x</i>:∃<i>i</i>  At(<i>r</i>,<i>i</i>,<i>x</i>)}。[`finish`](Proof/R5WReselectLast.lean#L40) 保证这些母项读至实长。[`make`](Proof/R5WReselectBodyMake.lean#L39) 构造孩子行图、等字母测试、行内弱降和末键比较的首差规则。[`paid`](Proof/R5WReselectBodyPay.lean#L39) 逐格分三类，闭格由闭母列支付，继承槽由首切选中的同名记录支付，新签发的直接孩子按原母登记。前两类各用一个见证同时给两条严格界。

**为什么矛盾。** [`assemble`](Proof/R5WReselectBridge.lean#L68) 对每个 <i>X</i> 固定 δ = (Order.prices <i>X</i>).some，两项共用此值。[`resolve`](Proof/R5WReselectLast.lean#L71) 补上 [`change`](Proof/R5WReselectChange.lean#L69) 的相邻切换名规律。[`Paid.stop`](Proof/R5WReselectStop.lean#L65) 用 [`covers`、`same`、`registered`](Proof/R5WReselectFull.lean#L58) 将同一登记图转到补全表，并用 [`windows`](Proof/R5WReselectLate.lean#L67) 和 [`result`](Proof/R5WReselectStop.lean#L30) 给出极限闭合所需条件。核心反证见 [`R5WModelReview.stop`](Proof/R5WModelReviewCut.lean#L94)。

1. 从 [`candidate`](Proof/R5WReselectStop.lean#L47) 给出的首切零名降列出发，[`initial`](Proof/R5WDescentInitial.lean#L100) 沿各切的最小坏名得到末切实选降列。这时才由 [`retained`](Proof/R5WDescentTerminal.lean#L31) 取表示该列的一份签发 <i>r</i> 及高于全列所有继承槽的正名 <i>a</i>，证明它在每一切都保留。
2. 对此 <i>a</i>,<i>r</i> 应用 `body`。[`readback`](Proof/R5WReadBody.lean#L74) 用 [`Split.constant`、`candidate`](Proof/R5WReadPool.lean#L29) 从孩子行抽出同标签、同标志的严格降列。闭格和继承槽两种情形均被替换论证排除，剩下首切名为 ↑<i>a</i> 的候选降列，且各项确为原签发中的直接孩子。
3. 这次固定名 ↑<i>a</i> 再作 [`propagate`](Proof/R5WDescentEvents.lean#L132)。在相邻切上，[`Shift.moved`](Proof/R5WDescentCuts.lean#L52) 保证该列的键仍严格下降，新名弱降且达到最小值。若最小新名低于 ↑<i>a</i>，取达到该名的一项，其尾列使它成为坏首项，故不低于该切最小坏名。`send` 给出的同名记录经 [`picked`](Proof/R5WModelReviewChoice.lean#L131) 得 `selected`，立即违反 [`replacement`、`Moved.special`](Proof/R4ForestFiber.lean#L95)。极限切用 [`Cursors.limit`](Proof/R5WDescentCuts.lean#L93) 保证存留项的游标最终稳定，再用 [`ClosedAtLimits`](Proof/R5WDescentEvents.lean#L114) 使本次输出的逐点稳定极限仍由旧部图表示。于是末切仍选中了名为 ↑<i>a</i> 的记录，而 `registered` 保证末切已全部读尽，名只能为 ⊥。

这排除了反设路径。按依赖关系回查，[`endpoint_extend`](Proof/R5WReselectReview.lean#L95) 经 [`iso`](Proof/R5WReselectBridge.lean#L82) 使用各层 `safe`。[`checked_endpoint`](Proof/R5WReselectReviewChecked.lean#L23) 尚取两个证明参数，[`send_endpoint`](Proof/R5WReselectReviewBody.lean#L26) 已代入 `actual_body`，[`R5WEquality.endpoint`](Proof/R5WEquality.lean#L10) 最后代入 `Paid.sendProof`。

## 6　原始定义上的交叉核对与结论边界

**核对两端。** [`native_domain`、`seed_values`、`step_run`](Proof/R5WEqualityAudit.lean#L16) 将弱侧还原为所有满足 `∃ n, Dynamics.Path (Dynamics.seed n) s` 的合法序列，直接取 `List.Lex (· < ·)`。一个序列即使有多条生成路径也只占一个位置。普通侧的 [`forest`](Proof/R5WEqualityAudit.lean#L25) 用从零起算的父号明写终点，外层为一空列和一列单格，单格的父号为 0，附高两列的父号依次为 `[1,1]` 与 `[2]`。[`expansion`](Proof/R5WEqualityAudit.lean#L35) 从种子的编码重算三步，逐步还原为 `BTBMS.expand`，再由 [`generated`](Proof/R5WEqualityAudit.lean#L53) 重建标准性。[`point_eq`](Proof/R5WEqualityAudit.lean#L60) 将所得标准式与 <i>p</i> 对齐。

**核对同构。** [`R5WReselectReview.final`](Proof/R5WReselectReviewFinal.lean#L9) 用缩写重述 `endpoint`，两者共用证明。[`independent`](Proof/R5WEqualityAudit.lean#L72) 直接向 `checked_endpoint` 提供 `Paid.sendProof` 和 `Paid.body`，并在底层森林的 `<` 上陈述结论。逐点保秩的证明则从各层的模型结论重新构造同构，仍与主证明共用底层引理。

1. [`named_model`](Proof/R5WEqualityAudit.lean#L99) 在原载体上保持原语言关系并解释新增测试。[`same_execution`](Proof/R5WEqualityAudit.lean#L88) 把同一模型、同一请求、同一价格上的发送和读回直接装入 `Paid.Last`。[`all_models`](Proof/R5WEqualityAudit.lean#L109) 据此排除每层的反设降列。
2. [`full_cut`](Proof/R5WEqualityAudit.lean#L125) 用 [`read_range`](Proof/R4ValiditySegment.lean#L53) 对任意标准前驱证明满射。[`ranks`](Proof/R5WEqualityAudit.lean#L138) 将 `iso_cofinal` 给出的同构取逆后与 `full_cut` 合成，再用 `Ordinal.typein_apply` 得到开头的逐点等式。

**核对基本列的极限。** 令 <i>p</i><sub><i>n</i></sub> 为 <i>p</i> 按下标 <i>n</i> 展开的标准式。[`path`](Proof/R5WEqualityWindowFS.lean#L26) 核实完整路径，[`cofinal`](Proof/R5WEqualityWindowFS.lean#L44) 证明每个 <i>x</i> ∈ <i>I</i> 都严格小于某个 <i>p</i><sub><i>n</i></sub>。记 <i>r</i><sub><i>n</i></sub> 为标准域中 <i>p</i><sub><i>n</i></sub> 的严格前驱序型。[`rank_eq`](Proof/R5WEqualityWindowRank.lean#L33) 确认 <i>r</i><sub><i>n</i></sub> 就是 <i>p</i><sub><i>n</i></sub> 在 <i>I</i> 中的秩。[`increasing`](Proof/R5WEqualityWindowRank.lean#L37)、[`bounded`](Proof/R5WEqualityWindowRank.lean#L43) 和 [`supremum`](Proof/R5WEqualityWindowRank.lean#L56) 合起来给出

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="equations/proof-06-dark.svg">
    <img alt="r_n &lt; r_(n+1) &lt; W, supn &lt; ωr_n = W." src="equations/proof-06-light.svg">
  </picture>
</p>

**逻辑前提。** [`#print axioms endpoint`](Proof/R5WEquality.lean#L32) 和 [`#print axioms R5WEqualityAudit.ranks`](Proof/R5WEqualityAudit.lean#L185) 只列出 `propext`、`Classical.choice`、`Quot.sound`。主定理无需弱 Mahlo 假设、整个普通 BTBMS 良序或截至 <i>E</i> 的良序。[`rank_std`、`rank_stack`](Proof/R5WReselectReviewStd.lean#L50) 在另给相应良序后，才把严格初段序型写成较大域中的 `typein`。第 1 节用了实际展开的共尾性。[`CertificateBridge.equality`](Proof/CertificateBridge.lean#L18) 所要求的闭段良序和证书族并非主定理的前提。

**与 iBLP 的区别。** 以下只作背景比较。所引 `KPLevels.Location` 和 `IBLPShift.Seeds` 两个上游模块都在本仓库的构建清单之外。

对 iBLP 的 `030111`，即 `fromLimit 0 [3,0,1,1,1]`，上游 [`K_window`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/KPLevels/Location.lean#L29) 给出 <i>R</i>(030111) ≤ <i>W</i>。令 <i>G</i><sub><i>m</i></sub> 为 iBLP 的 `IBLP.Shift.F m`，与普通 BTBMS 的 <i>F</i><sub><i>n</i></sub> 分属两个系统。由 [`J_eq`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Seeds.lean#L18)、[`J_sup`、`F_mono`](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Seeds.lean#L115) 可知 <i>R</i>(030111) = sup<sub><i>n</i></sub><i>R</i>(<i>G</i><sub><i>n</i>+2</sub>)，且各项严格递增。由于每个 <i>b</i><sub><i>d</i></sub> &lt; <i>W</i> 且种子秩共尾，<i>R</i>(030111) = <i>W</i> 当且仅当每个 <i>d</i> 都有某个 <i>m</i> 使 <i>b</i><sub><i>d</i></sub> &lt; <i>R</i>(<i>G</i><sub><i>m</i></sub>)。这项共尾比较仍需另证。

本仓库也没有从 3211 的等式推出 KP<sub>ω</sub> + ∃ω<sub>1</sub> 的可证良序序数等于普通 BTBMS 中另一点 <i>Q</i><sub><i>B</i></sub> 的秩。该点的森林写法见 [`R4Forest.qb`](Proof/R4ForestQB.lean#L10)。
