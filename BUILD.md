# 构建上游依赖

在仓库根目录用 Bash 执行。需要 Python 3.12 或更新版本（仅标准库）、Lean 4.33.1 和支持符号链接的文件系统。联网下载用 curl，从头准备外部库还需 Git 和 Lake。使用 [elan](https://github.com/leanprover/elan) 时可先运行 `elan toolchain install "$(cat lean-toolchain)"`。

## 准备固定源码

```bash
python3 -B scripts/prepare.py
```

脚本按[来源锁](SOURCES.md)中的完整提交号获取四个归档和一个单文件，缓存到 `.build/inputs/`。它核对源码树、各模块及重放器的 SHA-256，并将 Lake 清单中的 11 个版本与锁逐一比较。全部通过后才生成 `.build/repos/`。固定提交不可用时不会改取分支。请保留原始源码树，将构建产物放在树外。若缓存损坏，移走出错的输入再试。已有 `.build/repos/` 时使用以下离线检查。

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

## 构建 3097 个模块

```bash
python3 -B scripts/build-upstream.py -j 4
```

脚本重新核验源码与导入图，只向 Lean 暴露当前输出和 `LIBS` 中的外部包。若仅缺 `Mathlib.SetTheory.Cardinal.Cofinality.Club`，脚本从 `MATHLIB` 补编并在输出中链接同版数学库的其余目录。请保持外库路径不变。内存不足时可降低 `-j`。

输出目录 `.build/upstream/` 必须为空或尚不存在。成功时其中的 `upstream-modules.txt` 列出全部 3097 个模块。本地证明可使用 `"$PWD/.build/upstream:$LIBS"` 作为上游搜索路径。内核重放器位于 `.build/repos/ptopin/Replay.lean`。构建上游本身不执行本地证明审计或内核重放。

如需先试编小样本，另用新目录，避免影响完整构建。

```bash
python3 -B scripts/build-upstream.py --target BTBMS.Expansion --out .build/sample -j 2
```
