# 上游来源与版本

[upstream-lock.json](scripts/upstream-lock.json) 固定 Lean 版本、上游快照、外部库提交、编译选项和 3097 个模块的相对路径、SHA-256 及直接导入。第三方源码由[准备脚本](scripts/prepare.py)按需获取，构建步骤见 [BUILD.md](BUILD.md)。

| `.build/repos/` 下的位置 | 仓库与提交 | 模块数 |
| --- | --- | ---: |
| `ptopin/` | [Phyrion1343/WO-PTO-Lean](https://github.com/Phyrion1343/WO-PTO-Lean/tree/b4dc2463930f30eea58652e6055ad94e9380e1be) `b4dc2463930f30eea58652e6055ad94e9380e1be` | 2085 |
| `iblp_latest/` | [zball-bz/IBLP-PTO-Lean](https://github.com/zball-bz/IBLP-PTO-Lean/tree/22a16f5008816ea8c52de9e37b3748202c3b0102) `22a16f5008816ea8c52de9e37b3748202c3b0102` | 387 |
| `IBLP030.lean` | [hzyhhzy/laver-table-results 中的单文件](https://github.com/hzyhhzy/laver-table-results/blob/d736642700645d84b608f9cf264a91f80889d543/iblp/030/lean/IBLP030.lean) `d736642700645d84b608f9cf264a91f80889d543` | 1 |
| `tb1/` | [Phyrion1343/TBMS-1Y-Lean](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2) `be6ab829f27091d9d98b2e09d3d5532cc7a159e2` | 617 |
| `btb/` | [zball-bz/btbms-formalization](https://github.com/zball-bz/btbms-formalization/tree/4f31c78af5b13e779a2a98c2e93db511be2ef83d) `4f31c78af5b13e779a2a98c2e93db511be2ef83d` | 7 |

WO-PTO 的全部 2085 项、`Replay.lean` 和 `lake-manifest.json` 均取自 `ptopin`。本证明没有模块取自同仓库的 `b5f737827cd4d3d5f1f6be793d3b70f7a983c1d8`，请勿叠加该提交或用它覆盖同名文件。`btb/lean/BTBMS/` 仅选取 `Syntax`、`Expansion`、`Mahlo`、`Statement`、`Plan.Spine`、`Plan.U1` 和 `Plan.U2`。

## 核验方法

离线输入文件名为 `ptopin.tgz`、`iblp_latest.tgz`、`IBLP030.lean`、`tb1.tgz` 和 `btb.tgz`。归档去掉单一顶层目录后，按相对路径排序，每个文件依次写入小写十六进制 SHA-256、两个空格、以 `/` 分隔的相对路径和换行符。将所有行拼接为 UTF-8 字节后取 SHA-256，即 `treeSHA256`。顶层目录名和压缩方式不影响结果。单文件和各模块直接对原始字节取 SHA-256。

`modules` 中的 `stage` 将前三项归为第 1 组（2473 个模块），`tb1` 和 `btb` 分别为第 2、3 组。构建脚本用 Lean 解析导入，按首次出现顺序去重，检查各组不引用后面的组，再按依赖关系并行编译。每个源码根目录的附加编译参数见 `rootOptions`。

外部库提交号见 `externalRevisions`，对应 `ptopin/lake-manifest.json` 的 11 个包，含 mathlib `eba3d887fc52c98627f4b81507c0efc3096e91b9`。外部库由用户另行准备，不计入上述 3097 项。`ptopin/Replay.lean` 的摘要单列在 `replaySHA256`。
