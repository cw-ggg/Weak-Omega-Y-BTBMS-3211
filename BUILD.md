# 构建依赖与复验定理

在仓库根目录用 Bash 执行。需要 Python 3.12 或更新版本（仅标准库）、Lean 4.33.1 和支持符号链接的文件系统。联网下载用 curl，从头准备外部库还需 Git 和 Lake。使用 [elan](https://github.com/leanprover/elan) 时可先运行 `elan toolchain install "$(cat lean-toolchain)"`。

## 准备固定源码

```bash
python3 -B scripts/prepare.py
```

脚本按[来源锁](SOURCES.md)中的完整提交号获取五个归档和一个单文件，缓存到 `.build/inputs/`。它核对源码树、各模块及重放器的 SHA-256，并将 Lake 清单中的 11 个版本与锁逐一比较。全部通过后才生成 `.build/repos/`。固定提交不可用时不会改取分支。请保留原始源码树，将构建产物放在树外。若缓存损坏，移走出错的输入再试。已有 `.build/repos/` 时使用以下离线检查。

```bash
python3 -B scripts/prepare.py --check-only
python3 -B scripts/build-upstream.py --check
```

第二条命令还用 Lean 解析全部模块的导入，核对直接依赖、分组顺序以及无环性，无需已编译的外部库。加 `--list` 可将模块名逐行输出到标准输出。离线机器也可以复制已备好的 `.build/inputs/`，在尚无 `.build/repos/` 时执行 `python3 -B scripts/prepare.py --inputs .build/inputs`，缺文件时会直接报错。

## 准备外部库

已有匹配的外部库时，设置 `MATHLIB` 为含 `Mathlib/` 的源码根目录，`LIBS` 为含外部 `.olean` 的绝对目录列表，用 `:` 分隔。只列入锁定的外部库。工具链、这些源码和编译产物须可信，清单检查无法鉴定用户提供的二进制文件。

新机器可用已验证的 Lake 清单建独立工作区。保留原清单，不运行 `lake update`。

```bash
mkdir -p .build/deps
cp .build/repos/ptopin/{lakefile.toml,lake-manifest.json,lean-toolchain} .build/deps/
(
  set -e
  cd .build/deps
  lake build Mathlib ConstructibleUniverse YesMetaZFC
)
export MATHLIB="$PWD/.build/deps/.lake/packages/mathlib"
export LIBS=$(IFS=:; libs=("$PWD"/.build/deps/.lake/packages/*/.lake/build/lib/lean/); echo "${libs[*]}")
```

## 构建 4440 个模块

```bash
python3 -B scripts/build-upstream.py -j 4
```

脚本重新核验源码与导入图，只向 Lean 暴露当前输出和 `LIBS` 中的外部包。若仅缺 `Mathlib.SetTheory.Cardinal.Cofinality.Club`，脚本从 `MATHLIB` 补编并在输出中链接同版数学库的其余目录。请保持外库路径不变。内存不足时可降低 `-j`。

输出目录 `.build/upstream/` 必须为空或尚不存在。成功时其中的 `upstream-modules.txt` 列出全部 4440 个模块。本地证明可使用 `"$PWD/.build/upstream:$LIBS"` 作为上游搜索路径。内核重放器位于 `.build/repos/ptopin/Replay.lean`。构建上游本身不执行本地证明审计或内核重放。

如需先试编小样本，另用新目录，避免影响完整构建。

```bash
python3 -B scripts/build-upstream.py --target BTBMS.Expansion --out .build/sample -j 2
```

## 复验三域等式、高位互译与展开

在同一个终端中运行

```bash
python3 -B scripts/verify.py -j 4
```

请使用新的工作副本，或预先移走 `.build/proof/` 和 `.build/verify/` 中的旧产物。脚本按 [PROOF.sha256](PROOF.sha256) 逐份核对本地源码，用 `lean --deps-json --stdin` 检查直接导入，再使用 `-DElab.async=false -DwarningAsError=true` 重编。已验证的输入只向 Lean 提供工具链、锁定的上游模块和外部库。

| 检查 | 本版结果 |
|---|---|
| 本地严编 | 共 1602 个模块，包含原有的 699 个模块。82 个 `R5Tri` 模块给出三域等式、普通侧地址及辅助定理，247 个 `R5High` 模块证明逐项比较及高位种子的双向互译，30 个 `R5Point` 模块给出高位点的秩与展开，362 个 `R5Series`、21 个 `R5Translator` 和 161 个算术与分层模块给出种子之后的互译和统一程序 |
| 公理审计 | 32,446 条记录，32,397 个不同声明，核对了 49 条重复记录。公理限于 `propext`、`Classical.choice`、`Quot.sound` 的子集 |
| 本地联合重放 | `Replay.lean` 重放 32,378 个安全声明。另有 19 个编译器生成的运行时助手，脚本逐名核对，它们全在证明闭包之外 |
| 空环境重放 | [入口清单](scripts/verify.py)中的 1674 项合计 87,755 个类型和 83,223 个完整值，共享依赖只计一次，零跳过 |

审计与重放记录见 `.build/verify/`。`audit.log` 覆盖本地声明，`replay.log` 记录联合重放。[闭包检查](scripts/R5EqualityClosure.lean.in)从 `mkEmptyEnvironment 0` 起步，按类型、完整值和归纳结构追踪每个入口，核对重建结果。`closure.log` 给出逐根增量，`graph.tsv` 和 `records.tsv` 可追踪依赖及来源。`OmegaY.Canonical.growColumn.eq_def` 在上游有两份同型异证，闭包采用 `Locality` 的证明。检查器还在独立扩展中重放 `Fuel` 所需的两个额外依赖，核验其证明和类型。

[三域导读](TRIAD.md)说明高位种子、末添 2、4、5、6、7、8、9 的对应及其展开，并给出末添 8 后的双头路径、直接译码、非增指标代换与局部指数的覆盖范围。[统一入口](Proof/R5TranslatorUnified.lean#L15-L26)的两个函数、成功条件、双向互逆与保秩性都在 1674 项入口中。`R5TriAnchorSamples` 中的有限核算不承担一般等秩结论。
