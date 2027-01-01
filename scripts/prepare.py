#!/usr/bin/env python3
"""按固定提交准备上游源码，或用 --check-only 离线核对已有源码。"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / '.build'
REPOS = BUILD / 'repos'
LOCK_BYTES = Path(__file__).with_name("upstream-lock.json").read_bytes()
if hashlib.sha256(LOCK_BYTES).hexdigest() != "b7fc4eb46703e8cf4e502ff33cd8228bdcd26bce85f0b335daec54c657373cbf":
    sys.exit("upstream-lock.json SHA-256 不符")
LOCK = json.loads(LOCK_BYTES)
SOURCES = LOCK["snapshots"]


def require(ok, what):
    if not ok:
        raise ValueError(what)


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def download(item):
    name, spec = item
    repo, rev = spec['github'], spec['rev']
    require(re.fullmatch(r'[\w.-]+/[\w.-]+', repo) and re.fullmatch('[0-9a-f]{40}', rev), name)
    if 'file' in spec:
        url = f"https://api.github.com/repos/{repo}/contents/{spec['file']}?ref={rev}"
    else:
        url = f'https://codeload.github.com/{repo}/tar.gz/{rev}'
    dest = BUILD / 'inputs' / archive(name)
    if dest.is_file():
        return
    print('下载', name, repo, rev, flush=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as d:
        path = Path(d) / archive(name)
        subprocess.run(['curl', '-q', '-fsS', '--proto', '=https', '--retry', '2',
                        '--connect-timeout', '30', '--max-time', '600',
                        '-H', 'Accept: application/vnd.github.raw+json', '-o', path, url], check=True)
        path.rename(dest)


def unpack(path, dst, rev):
    # 只写单一顶层目录下的普通文件，忽略归档给出的权限、属主与时间。
    with tarfile.open(path, 'r:gz') as tf:
        require(tf.pax_headers.get('comment', rev) == rev, f'{path.name} 提交号不符')
        root = None
        for entry in tf:
            parts = entry.name.split('/')
            root = root or parts[0]
            require(root == parts[0] and not {'', '..', '.'}.intersection(parts), entry.name)
            if entry.isdir():
                continue
            require(entry.isfile() and len(parts) > 1, entry.name)
            out = dst.joinpath(*parts[1:])
            out.parent.mkdir(parents=True, exist_ok=True)
            with tf.extractfile(entry) as src, out.open('xb') as target:
                shutil.copyfileobj(src, target)


def verify_tree(folder, spec):
    # 固定相对路径与文件字节，允许不同的 gzip 封装及顶层目录名。
    hashes = {}
    for p in folder.rglob('*'):
        require(not p.is_symlink(), f'不接受符号链接 {p}')
        if p.is_file():
            hashes[p.relative_to(folder).as_posix()] = digest(p)
    lines = ''.join(f'{hashes[n]}  {n}\n' for n in sorted(hashes))
    require(hashlib.sha256(lines.encode()).hexdigest() == spec['treeSHA256'],
            f"{folder.name} 源码树摘要不符 {spec['github']}@{spec['rev']}")


def archive(name):
    return name if 'file' in SOURCES[name] else name + '.tgz'


def stage(inputs, repos):
    repos.mkdir()
    for name, spec in SOURCES.items():
        src = inputs / archive(name)
        if 'file' in spec:
            shutil.copyfile(src, repos / name)
        else:
            unpack(src, repos / name, spec['rev'])


def check(repos):
    for name, spec in SOURCES.items():
        path = repos / name
        require(not path.is_symlink(), f'不接受符号链接 {path}')
        if 'file' in spec:
            require(digest(path) == spec['sha256'], f'{name} 摘要不符')
        else:
            verify_tree(path, spec)
    require(digest(repos / 'ptopin/Replay.lean') == LOCK['replaySHA256'], 'Replay.lean 摘要不符')
    manifest = json.loads((repos / 'ptopin/lake-manifest.json').read_text(encoding='utf-8'))
    revisions = {p['name'].strip('«»'): p['rev'] for p in manifest['packages']}
    require(revisions == LOCK['externalRevisions'], '外部库版本与锁不符')
    for row in LOCK['modules'].values():
        path = Path(row['path'])
        require(not path.is_absolute() and '..' not in path.parts and path.parts[0] in SOURCES,
                f'模块路径不符 {path}')
        require(digest(repos / path) == row['sha256'], f'模块摘要不符 {path}')
    print(f"已核对 {len(SOURCES)} 个源码输入、{len(LOCK['modules'])} 个模块、Replay.lean 和 "
          f'{len(revisions)} 个外部库的清单版本。', file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs', type=Path, help='只用指定目录内的归档和单文件，离线准备')
    parser.add_argument('--check-only', action='store_true', help='只读核验现有源码或临时解包 --inputs')
    parser.add_argument('--repos', type=Path, help='离线核验另一个源码目录，仅与 --check-only 同用')
    args = parser.parse_args()
    if args.repos and (not args.check_only or args.inputs):
        parser.error('--repos 仅用于 --check-only 且不能与 --inputs 同用')
    if args.check_only and not args.inputs:
        check(args.repos or REPOS)
        return
    if not args.check_only and (REPOS.exists() or REPOS.is_symlink()):
        parser.error('.build/repos 已存在，请用 --check-only 核验，或先移走原目录')
    BUILD.mkdir(exist_ok=True)
    if not args.inputs:
        args.inputs = BUILD / 'inputs'
        args.inputs.mkdir(exist_ok=True)
        with ThreadPoolExecutor(4) as pool:
            list(pool.map(download, SOURCES.items()))
    with tempfile.TemporaryDirectory(dir=BUILD) as temp:
        repos = Path(temp) / 'repos'
        stage(args.inputs, repos)
        check(repos)
        if not args.check_only:
            repos.rename(REPOS)
            print('已准备 .build/repos')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, EOFError, tarfile.TarError, subprocess.CalledProcessError) as exc:
        sys.exit(f'prepare.py: {exc}')
