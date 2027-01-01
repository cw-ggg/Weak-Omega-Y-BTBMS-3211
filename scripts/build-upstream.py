#!/usr/bin/env python3
"""核对并构建锁定的 4755 个上游模块。--check 只核对源码、外库版本清单及导入图。"""
import argparse
import collections
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import graphlib
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from prepare import BUILD, LOCK, REPOS, check

CLUB = 'Mathlib.SetTheory.Cardinal.Cofinality.Club'
BUILTIN = {'Init', 'Lean', 'Std'}
EXTERNAL = {'Mathlib', 'ConstructibleUniverse', 'YesMetaZFC', 'Batteries', 'Aesop',
            'Qq', 'ImportGraph', 'Plausible', 'ProofWidgets', 'LeanSearchClient', 'Cli'}


def compile_flags(name, stage, options):
    if stage == 5:
        return ['-j2', '-s65536', '-DElab.async=false'] + options
    limit = [] if name.startswith('BTBMS.') else ['-M6000']
    return ['-j2', *limit, *options]


def module_file(name, suffix):
    return Path(name.replace('.', '/') + suffix)


def read_source(path, row):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != row['sha256']:
        raise ValueError(f"源码 SHA-256 不符：{row['path']}")
    return data


def verify(args, lean, env, lock):
    modules = lock['modules']
    if collections.Counter(r['stage'] for r in modules.values()) != {1: 3356, 2: 664, 3: 38, 4: 382, 5: 315}:
        raise ValueError('各阶段模块计数不符')
    files, options = {}, {}
    for name, row in modules.items():
        if not re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*', name) or name.split('.')[0] in BUILTIN | EXTERNAL:
            raise ValueError(f'非法锁定模块：{name}')
        rel = Path(row['path'])
        root = rel.parents[name.count('.')]
        if rel.is_absolute() or '..' in rel.parts or rel != root / module_file(name, '.lean'):
            raise ValueError(f'模块路径不符：{name}')
        options[name] = lock['rootOptions'][root.as_posix()]
        files[name] = args.repos / rel

    # Lean 的批量头部解析器同时处理 module、隐式 Init、修饰符和嵌套注释。
    result = subprocess.run([lean, '--deps-json', '--stdin'], env=env, check=True,
                            input=''.join(f'{p}\n' for p in files.values()),
                            text=True, stdout=subprocess.PIPE)
    graph, external = {}, set()
    for name, header in zip(modules, json.loads(result.stdout)['imports'], strict=True):
        if header['errors']:
            raise ValueError(f"{name}: {header['errors']}")
        imports = list(dict.fromkeys(i['module'] for i in header['result']['imports']))
        if imports != modules[name]['imports']:
            raise ValueError(f'{name} 的直接依赖与锁定清单不符')
        graph[name] = set()
        for dep in imports:
            if dep in modules:
                if modules[dep]['stage'] > modules[name]['stage']:
                    raise ValueError(f'前一阶段引用后一阶段：{name} → {dep}')
                graph[name].add(dep)
            elif dep.split('.')[0] in BUILTIN | EXTERNAL:
                external.add(dep)
            else:
                raise ValueError(f'未锁定依赖：{name} → {dep}')
    order = list(graphlib.TopologicalSorter(graph).static_order())
    print(f'已核对 {len(modules)} 份源码、{sum(map(len, graph.values()))} 条内部依赖、'
          f'{len(external)} 个外部直接依赖（含 Lean 内置模块），无环。', file=sys.stderr)
    return files, options, graph, order


def expose_external(search_path, dest):
    # 不将调用者的路径直接拼入 LEAN_PATH，尤其不能让同名的旧 .olean 兜底。
    dest.mkdir()
    for item in filter(None, search_path.split(os.pathsep)):
        base = Path(item).resolve()
        if not base.is_dir():
            raise ValueError(f'外部库目录不存在：{base}')
        for entry in base.iterdir():
            if entry.name.split('.')[0] in EXTERNAL and not (dest / entry.name).is_symlink():
                (dest / entry.name).symlink_to(entry, target_is_directory=entry.is_dir())


def ensure_club(lean, env, external, out):
    # Lean 先选顶层包目录。缺 Club 时，沿路径建目录，其余条目链接到外部产物。
    rel = module_file(CLUB, '.olean')
    if (external / rel).is_file():
        return
    if not os.getenv('MATHLIB'):
        raise ValueError(f'缺少 {CLUB}，请设置 MATHLIB 指向同版本 mathlib 源码')
    src = Path(os.environ['MATHLIB']).resolve()
    file = src / rel.with_suffix('.lean')
    if not file.is_file():
        raise ValueError(f'找不到 {file}')
    parent = Path('Mathlib')
    for part in rel.with_suffix('').parts[1:]:
        (out / parent).mkdir()
        for entry in (external / parent).iterdir():
            if entry.name != part and not (part == 'Club' and entry.name.startswith('Club.')):
                (out / parent / entry.name).symlink_to(entry.resolve(), target_is_directory=entry.is_dir())
        parent /= part
    subprocess.run([lean, '-j2', '-R', src, '-o', out / rel, file], env=env, cwd=out, check=True)


def parallel_build(graph, order, jobs, compile_one):
    # 优先启动后继链较长的模块，缩短末尾的串行等待。
    depth = dict.fromkeys(graph, 0)
    for name in reversed(order):
        if name in graph:
            for dep in graph[name]:
                depth[dep] = max(depth[dep], depth[name] + 1)
    scheduler = graphlib.TopologicalSorter(graph)
    scheduler.prepare()
    ready, active, count = [], {}, 0
    with ThreadPoolExecutor(jobs) as pool:
        while scheduler.is_active():
            for name in scheduler.get_ready():
                heapq.heappush(ready, (-depth[name], name))
            while ready and len(active) < jobs:
                _, name = heapq.heappop(ready)
                active[pool.submit(compile_one, name)] = name
            for task in wait(active, return_when=FIRST_COMPLETED).done:
                task.result()
                scheduler.done(active.pop(task))
                count += 1
                if count % 100 == 0 or count == len(graph):
                    print(f'已复建 {count}/{len(graph)}', file=sys.stderr)


def build(args, lean, env, modules, files, options, graph, order):
    out = args.out.resolve()
    if os.pathsep in str(out) or args.out.is_symlink():
        raise ValueError('输出目录不可为符号链接或含路径列表分隔符')
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise ValueError('请指定空目录或新目录，不会复用已有产物')
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        work = Path(tmp)
        if any(entry != work for entry in out.iterdir()):
            raise ValueError('输出目录被其他进程占用')
        external = work / 'external'
        expose_external(os.environ['LIBS'], external)
        env['LEAN_PATH'] = os.pathsep.join(map(str, (out, external)))
        if any(CLUB in modules[name]['imports'] for name in graph):
            ensure_club(lean, env, external, out)
        for name in graph:
            for dep in modules[name]['imports']:
                if dep.split('.')[0] in EXTERNAL and not any(
                        (base / module_file(dep, '.olean')).is_file() for base in (out, external)):
                    raise ValueError(f'缺少已编译外部依赖：{name} → {dep}')

        def compile_one(name):
            # 只把复核过的源码字节交给 Lean，源目录中即使有旧产物也不可见。
            src = module_file(name, '.lean')
            dest = out / module_file(name, '.olean')
            (work / src).parent.mkdir(parents=True, exist_ok=True)
            (work / src).write_bytes(read_source(files[name], modules[name]))
            dest.parent.mkdir(parents=True, exist_ok=True)
            flags = compile_flags(name, modules[name]['stage'], options[name])
            cmd = [lean, *flags, '-o', dest, src]
            proc = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True)
            if (proc.returncode or not dest.is_file() or 'declaration uses `sorry`' in proc.stdout
                    or 'error:' in proc.stdout):
                raise ValueError(f'编译失败：{name}\n{proc.stdout}')

        parallel_build(graph, order, args.jobs, compile_one)
    (out / 'upstream-modules.txt').write_text(''.join(f'{m}\n' for m in sorted(graph)))


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--repos', type=Path, default=REPOS, help='已核对的上游源码目录')
    parser.add_argument('--lean', default='lean', help='Lean 4.33.1 可执行文件')
    parser.add_argument('--check', action='store_true', help='只检查，不编译')
    parser.add_argument('--out', type=Path, default=BUILD / 'upstream', help='输出至空目录或新目录')
    parser.add_argument('--jobs', '-j', type=int, default=4, help='并行 Lean 进程数')
    parser.add_argument('--target', action='append', help='仅选择此模块及其依赖，可重复')
    parser.add_argument('--list', action='store_true', help='将选定的联合重放模块列表输出到标准输出')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs 必须是正整数')
    if not args.check and not os.getenv('LIBS'):
        parser.error('请设置外部库搜索路径 LIBS')
    check(args.repos)
    lock = LOCK
    env = os.environ.copy()
    env.pop('LEAN_PATH', None)
    env.pop('LEAN_SRC_PATH', None)
    # 固定实际二进制，避免在临时目录运行时 elan 重新选择工具链。
    prefix = subprocess.check_output([args.lean, '--print-prefix'], env=env, text=True).strip()
    lean = Path(prefix).resolve() / 'bin' / 'lean'
    version = subprocess.check_output([lean, '--short-version'], env=env, text=True).strip()
    if version != '4.33.1' or version != lock['lean']:
        raise ValueError(f'需要 Lean 4.33.1，实际为 {version}')
    files, options, graph, order = verify(args, lean, env, lock)
    if args.target:
        selected = set(args.target)
        if unknown := selected - graph.keys():
            parser.error(f'未锁定目标：{sorted(unknown)}')
        for name in reversed(order):
            if name in selected:
                selected.update(graph[name])
        graph = {m: deps for m, deps in graph.items() if m in selected}
    if not args.check:
        build(args, lean, env, lock['modules'], files, options, graph, order)
    if args.list:
        print('\n'.join(sorted(graph)))


if __name__ == '__main__':
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        sys.exit(f'build-upstream.py: {exc}')
