# 上游来源与版本

## 定义与论证出处

- **无提取弱岩浆 ω-Y** 见 Phyrion 的[版本说明](https://github.com/Phyrion1343/omega-Y-Well-Ordering-Lean/blob/33c16a8ce8f7e01bb3794881f3ff9109474beaed/README.md)。本仓库直接使用 `WO-PTO-Lean` 中的[基本列](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OmegaY/Expansion/Build.lean#L238-L268)、[生成域](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OmegaY/Expansion/LegalDynamics.lean#L200)和[序型](https://github.com/Phyrion1343/WO-PTO-Lean/blob/b4dc2463930f30eea58652e6055ad94e9380e1be/OneYTruth/OmegaPTO/Native.lean)。
- **普通 BTBMS** 采用 test_alpha0 的[论文](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/paper/BTBMS_Independent_Reconstruction_20261027.pdf)和 zball-bz 的 Lean 形式化，见[展开、种子与标准域](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Expansion.lean#L194-L247)及[语法序](https://github.com/zball-bz/btbms-formalization/blob/4f31c78af5b13e779a2a98c2e93db511be2ef83d/lean/BTBMS/Statement.lean#L27-L30)。程序记法可对照 SmileLee-lyx 的 [ne-rewritten 普通版 `FS`](https://github.com/SmileLee-lyx/ne-rewritten/blob/06201a1749665a09fc67dac7cd2519bbb9bcc85b/src/notations/BM-like/BTBM.ts#L235)。
- **原版 iBLP** 的[图操作](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean#L150-L164)和[从极限出发的地址](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean#L14936-L14944)来自 HZY。严格初段的[秩函数](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/dependencies/IBLPShift/Ranks.lean#L120)沿用 zball-bz 的定义。
- **三域比较** 用到 zball-bz 的[单向界](https://github.com/zball-bz/IBLP-PTO-Lean/blob/22a16f5008816ea8c52de9e37b3748202c3b0102/lean/YNext/WeakBounds.lean#L35-L46)。反向界采用 HZY 的[有限树读入证明](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/ard/IBLP.md)中每列五叶的情形。有关高位点的讨论另见 HZY 的[有限整数点与极限](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/0d3409396b9cafe8cace3dc6cb18affa051ef520/research/ordinal-comparisons-20261226/papers/y_btbms/integers.zh.md)。
- **互译算法** 的普通侧原始展开见 Phyrion 的 [`Raw.run` 与 `fs`](https://github.com/Phyrion1343/TBMS-1Y-Lean/blob/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/tbms-y/btbms-lean/BFRaw.lean#L119-L139)，弱侧的祖先表和秩计算见同一作者的 [`ScaleRank`](https://github.com/Phyrion1343/1Y-OmegaY-Normalization-Lean/blob/9f424b41abc55520f2f99bd2564f9bcb27d81f40/omega-y/normalization/lean/ScaleRank.lean) 与 [`ScalePeriod`](https://github.com/Phyrion1343/1Y-OmegaY-Normalization-Lean/blob/9f424b41abc55520f2f99bd2564f9bcb27d81f40/omega-y/normalization/lean/ScalePeriod.lean)。本仓库的[统一程序和成功域定理](Proof/R5TranslatorNested.lean)在这两套原始输入上叙述。
- **通用互译** 采用 zball-bz 的[算法和证明稿](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/PROOF.md#L162-L227)，原作者的验证范围见 [STATUS](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/STATUS.md#L3-L13)。外层递归见 [`convert.cpp`](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/cpp/src/convert.cpp#L121-L206)，树和升层见[自返实头论证](https://github.com/zball-bz/BTBMS-OmegaY-Converter/blob/8218343701c6a49ff18ef955a93a1a07ea7631c7/full/template_self.md#L24-L118)。Lean 证明独立编写，原转换器不参与构建。范围见[互译导读](CONVERTER.md)。
- **普通 `311` 闭段** 使用 Phyrion 的[普通侧与 1-Y 的闭段对应](https://github.com/Phyrion1343/TBMS-1Y-Lean/blob/be6ab829f27091d9d98b2e09d3d5532cc7a159e2/README.md#L13-L21)和 [1-Y 到弱 ω-Y 的标准化](https://github.com/Phyrion1343/1Y-OmegaY-Normalization-Lean/blob/9f424b41abc55520f2f99bd2564f9bcb27d81f40/README.md#L20-L41)。[八位词的严格上界](Proof/R5ZChainNested.lean#L44-L52)参考 HZY 的[叶段分析](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/c661a684dab7905af3fdc3cc31ce1f1d77e7ade5/research/ordinal-comparisons-20261226/papers/iblp/leaf.md)及[分支论证](https://github.com/hzyhhzy/column-ordinal-notations-hzy/blob/c661a684dab7905af3fdc3cc31ce1f1d77e7ade5/research/ordinal-comparisons-20261226/papers/iblp/arms.md)。

## 构建所用的固定版本

[upstream-lock.json](scripts/upstream-lock.json) 固定 Lean 版本、上游快照、外部库提交、编译选项和 4755 个模块的相对路径、SHA-256 及直接导入。第三方源码由[准备脚本](scripts/prepare.py)按需获取，构建步骤见 [BUILD.md](BUILD.md)。

| `.build/repos/` 下的位置 | 仓库与提交 | 模块数 |
| --- | --- | ---: |
| `ptopin/` | [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean/tree/b4dc2463930f30eea58652e6055ad94e9380e1be) `b4dc2463930f30eea58652e6055ad94e9380e1be` | 2085 |
| `iblp_latest/` | [zball-bz/IBLP-PTO-Lean](https://github.com/zball-bz/IBLP-PTO-Lean/tree/22a16f5008816ea8c52de9e37b3748202c3b0102) `22a16f5008816ea8c52de9e37b3748202c3b0102` | 1348 |
| `IBLP030.lean` | [hzyhhzy/laver-table-results 中的单文件](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean) `d736642700645d84b608f9cf264a91f80889d543` | 1 |
| `tb1/` | [Phyrion1343/TBMS-1Y-Lean](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2) `be6ab829f27091d9d98b2e09d3d5532cc7a159e2` | 677 |
| `btb/` | [zball-bz/btbms-formalization](https://github.com/zball-bz/btbms-formalization/tree/4f31c78af5b13e779a2a98c2e93db511be2ef83d) `4f31c78af5b13e779a2a98c2e93db511be2ef83d` | 7 |
| `normalization/` | [Phyrion1343/1Y-OmegaY-Normalization-Lean](https://github.com/Phyrion1343/1Y-OmegaY-Normalization-Lean/tree/9f424b41abc55520f2f99bd2564f9bcb27d81f40) `9f424b41abc55520f2f99bd2564f9bcb27d81f40` | 637 |

WO-PTO 的全部 2085 项、`Replay.lean` 和 `lake-manifest.json` 均取自 `ptopin`。本证明没有模块取自同仓库的 `b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8`，请勿叠加该提交或用它覆盖同名文件。`btb/lean/BTBMS/` 仅选取 `Syntax`、`Expansion`、`Mahlo`、`Statement`、`Plan.Spine`、`Plan.U1` 和 `Plan.U2`。

## 核验方法

离线输入文件名为 `ptopin.tgz`、`iblp_latest.tgz`、`IBLP030.lean`、`tb1.tgz`、`btb.tgz` 和 `normalization.tgz`。归档去掉单一顶层目录后，按相对路径排序，每个文件依次写入小写十六进制 SHA-256、两个空格、以 `/` 分隔的相对路径和换行符。将所有行拼接为 UTF-8 字节后取 SHA-256，即 `treeSHA256`。顶层目录名和压缩方式不影响结果。单文件和各模块直接对原始字节取 SHA-256。

`modules` 中的 `stage` 将构建分为五组，依次含 3356、664、38、382、315 个模块。`YNext` 的导入跨越前三组。第四组给出祖先表和标准化定理。第五组增加 60 个 `tb1` 和 255 个 `normalization` 模块，包含原生低段互译和可执行的标准化。构建脚本用 Lean 解析导入，按首次出现顺序去重，检查各组不引用后面的组，再按依赖关系并行编译。每个源码根目录的附加编译参数见 `rootOptions`。

外部库提交号见 `externalRevisions`，对应 `ptopin/lake-manifest.json` 的 11 个包，含 mathlib `eba3d887fc52c98627f4b81507c0efc3096e91b9`。外部库由用户另行准备，不计入上述 4755 项。`ptopin/Replay.lean` 的摘要单列在 `replaySHA256`。

## 高位种子互译的源码

[逐项下界](Proof/R5HighLow.lean#L10-L19)和[反向严格界](Proof/R5HighIntegrate.lean#L48-L54)使用同一版普通 BTBMS 和无提取弱岩浆 ω-Y。两端取实际展开所得的子项。[高位种子的等秩定理](Proof/R5HighIntegrate.lean#L57-L63)和[双向算法](Proof/R5HighIntegrateTranslate.lean)均已纳入入口闭包重放。上游的 `OneYTruth` 模块随 `ptopin` 固定，带提升 1-Y 与无提取弱岩浆 ω-Y 的秩校准见 [`E_type`](Proof/R5PointWeak.lean#L16)。

## 祖先表和局部秩

第四组上游含 `omega-y/normalization/lean/` 中的 90 个模块和 `y1/normalization/` 中的 292 个模块。由 `ScaleRank` 和 `ScalePeriod` 引入，旧有 4058 个上游模块的来源及版本保持不变。[局部秩](Proof/R5SeriesCut.lean)使用 `OmegaY.Normalization.Scale.Table` 的祖先关系。[`core` 和 `native`](Proof/R5SeriesWeak.lean#L18-L24) 把计算结果接回无提取弱岩浆 ω-Y 的秩与实际展开。

[末添 6 的等秩证明](Proof/R5SeriesSixMatch.lean)用同一祖先表处理后段的代换。普通侧对应森林的[列编码和基本列](Proof/R5SeriesSixOrd.lean#L54-L68)来自普通 BTBMS 的实际展开。原始输入上的[识别算法](Proof/R5SeriesSixRun.lean)和[统一程序](Proof/R5TranslatorSix.lean)均只用上述版本。

末添 7、8 的[祖先表峰值](Proof/R5SeriesSevenPeak.lean)、[普通子项列](Proof/R5SeriesLadder.lean)和[扩展后的互译程序](Proof/R5TranslatorRows.lean)沿用相同的上游版本。

末添 9 的[逐行祖先关系](Proof/R5SeriesStairs.lean)、[局部秩比较](Proof/R5SeriesRowsBound.lean)、[母项等式](Proof/R5SeriesNine.lean)和[双向程序](Proof/R5TranslatorNine.lean)使用同一组固定版本。

[双头列的祖先表](Proof/R5SeriesFigure.lean)、[差分公式](Proof/R5SeriesFigureDifference.lean)、[原始输入译码](Proof/R5SeriesFigureFast.lean)和[统一程序](Proof/R5TranslatorDirect.lean)均在以上固定依赖内证明。[代换和嵌套](Proof/R5SeriesFigureNest.lean)、[双向识别](Proof/R5SeriesFigureRunNest.lean)和[成功域的比较](Proof/R5TranslatorNested.lean)沿用同一组上游模块。

[双裸头识别](Proof/R5SeriesFigureAnyWords.lean)、[非增指标代换](Proof/R5SeriesFigureArchOptimal.lean)、[局部 ε 极限](Proof/R5ELimitRank.lean)和[统一程序](Proof/R5TranslatorUnified.lean)均为本仓的证明和实现。弱侧使用上文列出的 Phyrion 祖先表及局部权，普通侧沿用同一组基本列、标准性和秩定义。[统一程序边界](Proof/R5TranslatorFrontier.lean)只涉及这些具体的算法。
