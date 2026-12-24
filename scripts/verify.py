#!/usr/bin/env python3
"""Rebuild Proof, audit all local declarations and replay the two proof closures."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess


PROOF = Path('Proof')
BUILD = Path('.build')
OUT = BUILD / 'proof'
CHECK = BUILD / 'verify'
REPLAY = BUILD / 'repos/ptopin/Replay.lean'
LEAN = ['lean', '-j2', '-DElab.async=false', '-DwarningAsError=true']

# Only these compiler-generated partial implementations may be omitted by
# Replay.lean. No exceptions are made in the endpoint or address closures.
HELPERS = {
    'OrdinalBridge.KCheck.KCheck': ['KCheck.fields', 'KCheck.physical'],
    'OrdinalBridge.KMore.KSecondFamily': ['KCheck.UnderK.Second.tail'],
    'QBase': ['KCheck.QB.chain'],
    'R4ForestF5': ['R4Forest.indices', 'R4Forest.liftChain'],
    'R4ForestQB': ['_private.R4ForestQB.0.R4Forest.' + n for n in
                   ('count', 'depth', 'depthCol', 'depthCols', 'lastMap', 'put')],
    'R4ValidityCode': ['R4Validity.enc'],
    'WordPrice': ['WordPrice.cursor'],
    'R5WCodeBase': ['R5WCode.ec', 'R5WCode.cc', 'R5WCode.unpack'],
    'R5WCodeLocal': ['R5WCode.ordered'],
    'R5WCodeRows': ['R5WCode.rows'],
}
EXPECTED = [(m, n + '._unsafe_rec') for m, names in HELPERS.items() for n in names]


def sources():
    files = {}
    manifest = []
    for path in sorted(PROOF.rglob('*.lean'), key=lambda p: p.as_posix()):
        name = '.'.join(path.relative_to(PROOF).with_suffix('').parts)
        if not re.fullmatch(r'[A-Za-z]\w*(?:\.[A-Za-z]\w*)*', name) or name in files:
            raise SystemExit(f'Invalid or duplicate module {path}')
        code = path.read_bytes()
        manifest.append(f'{hashlib.sha256(code).hexdigest()}  {path.as_posix()}')
        if re.search(rb'\b(sorry|sorryAx|axiom|unsafe|native_decide|admit)\b', code):
            raise SystemExit(f'Forbidden token in {path}')
        files[name] = path
    if len(files) != 699 or sum(n.startswith('OrdinalBridge.') for n in files) != 7:
        raise SystemExit('Expected 699 Proof modules including seven OrdinalBridge modules')
    if manifest != Path('PROOF.sha256').read_text().splitlines():
        raise SystemExit('Proof sources differ from PROOF.sha256')
    return files


def run(env, args, log, cwd=None):
    with log.open('w') as stream:
        result = subprocess.run([*LEAN, *args], env=env, cwd=cwd,
                                stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(f'Lean failed ({result.returncode}), see {log}\n' + log.read_text()[-3000:])


def compile_all(env, files, jobs):
    # The release sources have one plain import per line. Only Proof modules
    # participate in this graph. The audit templates are separate programs.
    graph = TopologicalSorter()
    for name, path in files.items():
        imports = re.findall(r'(?m)^import ([\w.]+)', path.read_text())
        graph.add(name, *(dep for dep in imports if dep in files))
    graph.prepare()
    logs = CHECK / 'compile'
    logs.mkdir(parents=True, exist_ok=True)

    def compile_one(name):
        path = files[name]
        obj = OUT / path.relative_to(PROOF).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        for suffix in ('', '.server', '.private'):
            Path(str(obj) + suffix).unlink(missing_ok=True)
        run(env, ['-R', PROOF, '-o', obj, path], logs / (name + '.log'))
        if not obj.is_file():
            raise SystemExit(f'Missing compiler output {obj}')

    done = 0
    pending = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        try:
            while graph.is_active():
                for name in graph.get_ready():
                    pending[pool.submit(compile_one, name)] = name
                for future in wait(pending, return_when=FIRST_COMPLETED).done:
                    future.result()
                    graph.done(pending.pop(future))
                    done += 1
                    if done % 25 == 0 or done == len(files):
                        print(f'Compiled {done}/{len(files)}', flush=True)
        finally:
            for future in pending:
                future.cancel()


def audit(env, modules):
    script = Path('scripts/Audit.lean.in').read_text()
    script = script.replace('-- MODULE_IMPORTS', '\n'.join('import ' + m for m in modules))
    script = script.replace('-- MODULE_NAMES', ', '.join('`' + m for m in modules))
    audit_file = CHECK / 'Audit.lean'
    audit_file.write_text(script)
    log = CHECK / 'audit.log'
    run(env, [audit_file], log)
    lines = log.read_text().splitlines()
    if sorted(s for s in lines if s.startswith('runtime ')) != sorted(
            f'runtime {m} {n}' for m, n in EXPECTED):
        raise SystemExit(f'Unexpected runtime implementations, see {log}')
    for name in ('endpoint', 'expand3211'):
        expected = f"'R5WEquality.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in lines:
            raise SystemExit(f'Unexpected axioms for {name}, see {log}')
        print(expected)
    summary = next((s for s in lines if re.fullmatch(
        rf'Axiom audit passed for [1-9]\d* declarations across {len(modules)} modules', s)), None)
    if not summary:
        raise SystemExit(f'Incomplete axiom audit, see {log}')
    print(summary, flush=True)

    log = CHECK / 'replay.log'
    run(env, ['--run', REPLAY, *modules], log)
    lines = log.read_text().splitlines()
    omitted = [f'outside kernel replay (unsafe or partial): {n}' for _, n in EXPECTED]
    if (sorted(lines[:-2]) != sorted(omitted) or len(lines) != len(omitted) + 2 or
            not re.fullmatch(rf'{len(modules)} modules, [1-9]\d* unique declarations, '
                             rf'{len(omitted)} unsafe or partial', lines[-2]) or
            lines[-1] != 'joint kernel replay complete'):
        raise SystemExit(f'Unexpected joint replay result, see {log}')
    print(*lines[-2:], sep='\n', flush=True)

    closure = CHECK / 'R5EqualityClosure.lean'
    closure.write_bytes(Path('scripts/R5EqualityClosure.lean.in').read_bytes())
    log = CHECK / 'closure.log'
    run(env, ['--run', closure.name], log, cwd=CHECK)
    text = log.read_text()
    if not all(s in text for s in ('empty_imports=0 ', 'endpoint kernel replay complete:',
                                    'unsafe_or_partial=0', 'address supplement replay complete:')):
        raise SystemExit(f'Incomplete proof replay, see {log}')
    print(text, end='', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-j', '--jobs', type=int, default=1, help='parallel module builds')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('jobs must be positive')
    if subprocess.check_output(['lean', '--short-version'], text=True).strip() != '4.33.1':
        parser.error('Lean 4.33.1 required')
    libs = [Path(p) for p in os.environ.get('LIBS', '').split(os.pathsep) if p]
    upstream = BUILD / 'upstream'
    if not libs or not upstream.is_dir() or not REPLAY.is_file():
        parser.error('Set LIBS and prepare .build/upstream and .build/repos/ptopin/Replay.lean first')
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in [OUT, upstream, *libs]))
    files = sources()
    print(f'Lean 4.33.1, checked PROOF.sha256, rebuilding {len(files)} modules', flush=True)
    compile_all(env, files, args.jobs)
    audit(env, sorted(files))
    if sources() != files:
        raise SystemExit('Source list changed during verification')
    print(f'Verification complete. Logs and proof graph in {CHECK}')


if __name__ == '__main__':
    main()
