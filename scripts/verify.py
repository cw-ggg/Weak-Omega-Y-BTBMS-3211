#!/usr/bin/env python3
"""Rebuild Proof, audit all local declarations and replay the joint proof closure from scratch."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import subprocess


PROOF = Path('Proof')
BUILD = Path('.build')
OUT = BUILD / 'proof'
CHECK = BUILD / 'verify'
REPLAY = BUILD / 'repos/ptopin/Replay.lean'
UPSTREAM = BUILD / "upstream"
STRICT = ['-j2', '-DElab.async=false', '-DwarningAsError=true']

EXTERNAL = {'Mathlib', 'ConstructibleUniverse', 'YesMetaZFC', 'Batteries', 'Aesop',
            'Qq', 'ImportGraph', 'Plausible', 'ProofWidgets', 'LeanSearchClient', 'Cli'}

# Source module, namespace, declaration kind and short names.
GROUPS = [
    ('R5WEquality', 'R5WEquality', 'thm', 'endpoint expand3211'),
    ('R5TriFinal', 'R5TriFinal', 'thm',
     'equality equality3211 omega3211 endpoint native address_path expand3211 wellOrder3211 '
     'ranks cofinal sharp cuts actions'),
    ('R5TriFinal', 'R5TriFinal', 'def', 'iblpOmega omegaBTBMS iblpBTBMS'),
    ('R5TriProbePath', 'R5TriProbe', 'thm',
     'follow_cons length code_L code_A raw_suffix raw_address decode generated first '
     'child_address children lt_next'),
    ('R5TriProbeRank', 'R5TriProbe', 'thm',
     'at_zero from_term return_step upper lower order position compare at_term upper_rank '
     'bounds increasing_L cofinal_L limit_L increasing_A zero_rank intermediate cofinal_A limit_A'),
    ('R5TriAnchor', 'R5TriAnchor', 'thm',
     'path_anchor path_jump path_peak peak_step paths lifted term_lt jump_limit attach_fixed shifted'),
    ('R5TriAnchorTransfer', 'R5TriAnchor', 'thm',
     'anchor_step stages upper Covers.descent Covers.bound lower'),
    ('R5HighLow', 'R5HighLow', 'thm', 'all_children pointwise all_seeds seed_le seed_lt_term'),
    ('R5PointAnchorSeed', 'R5PointAnchor', 'thm', 'seed_fixed J_rank'),
    ('R5PointAnchorFinal', 'R5PointAnchor', 'thm', 'peak_steps peak_cofinal D_steps D_fixed strict ranks narrow'),
    ('R5PointAnchorOuter', 'R5PointAnchor', 'thm', 'Move.transplant Move.lift_step Move.lift_le below_jump'),
    ('R5PointWeak', 'R5PointWeak', 'thm', 'seed_fixed E_type y_path seam4_values x4_zero strict4 x4_lt'),
    ('R5PointWeakRoot', 'R5PointWeak.Seam', 'thm', 'root_zero y_zero y_width'),
    ('R5PointWeakSteps', 'R5PointWeak', 'thm', 'a4_lub x4_lub x4_prev'),
    ('R5PointWeakCopy', 'R5PointWeak.Copy', 'thm', 'a4_expand a4_children'),
    ('R5PointWeakTriple', 'R5PointWeak.Triple', 'thm', 'expand6'),
    ('R5PointWeakLine', 'R5PointWeak.Line', 'thm', 'expand5 expand7 expand8'),
    ('R5PointWeakNine', 'R5PointWeak.Nine', 'thm', 'expand9 rows'),
    ('R5PointWeakGeneral', 'R5PointWeak.Seam', 'thm',
     'y_digits y_expand first second entry_values entry_zero extension_path ext_values ext_zero strict entry_lub ext_lub'),
    ('R5HighIntegratePriority', 'R5HighIntegrate', 'thm', 'priority'),
    ('R5HighIntegratePaid', 'R5HighIntegrate', 'thm', 'paid'),
    ('R5HighIntegrate', 'R5HighIntegrate', 'thm', 'continues upper seed'),
    ('R5HighIntegrateTranslate', 'R5HighIntegrate', 'def', 'toOrdinary index toWeak'),
    ('R5HighIntegrateTranslate', 'R5HighIntegrate', 'thm',
     'toOrdinary_root index_L toWeak_L ordinary_iff inverse equality rank forward backward between translated endpoint'),
    ('R5SeriesCut', 'R5Series', 'thm', 'wt_all wt_limit'),
    ('R5SeriesAdd', 'R5Series', 'thm', 'wt_add wt_repeat'),
    ('R5SeriesPower', 'R5Series', 'thm', 'wt_power wt_tower'),
    ('R5SeriesWeak', 'R5Series', 'thm', 'core'),
    ('R5SeriesLift', 'R5Series', 'thm', 'lifted'),
    ('R5SeriesJump', 'R5Series', 'thm', 'entry_child entry_rank a4_child a4_rank'),
    ('R5SeriesPath', 'R5Series.Ord', 'thm', 'band_path jump_path'),
    ('R5SeriesOrd', 'R5Series.Ord', 'thm', 'codeJ codeM M_children M_zero M_succ addressM'),
    ('R5SeriesMatch', 'R5Series', 'thm', 'jump_eq J_zero J_term J_shift J4 J4_child J_band J_eval'),
    ('R5SeriesFive', 'R5Series', 'thm', 'wrow_val'),
    ('R5SeriesIterate', 'R5Series', 'thm', 'level_succ level_fixed level_strict wrow_rank'),
    ('R5SeriesRise', 'R5Series', 'thm', 'm_row m_value m_fixed orow_step orow_base interior'),
    ('R5SeriesCodes', 'R5Series.Program', 'def', 'weak ordinary'),
    ('R5SeriesCodes', 'R5Series.Program', 'thm', 'ranks weak_val ordinary_val'),
    ('R5SeriesReadY', 'R5Series.Program', 'thm', 'readY_val'),
    ('R5SeriesReadB', 'R5Series.Program', 'thm', 'readB_val'),
    ('R5SeriesTranslate', 'R5Series.Program', 'def', 'toOrdinary toWeak'),
    ('R5SeriesTranslate', 'R5Series.Program', 'thm', 'graph inverse translated pair a4'),
    ('R5SeriesThree', 'R5Series', 'thm', 'val_three three_steps three_rank bridge'),
    ('R5SeriesAll', 'R5Series.Program', 'thm', 'top first_generation dropY dropB second_Y second_B bounds'),
    ('R5SeriesSingle', 'R5Series.Single', 'thm', 'W_val B_code W_rank rank W_ch children'),
    ('R5SeriesSingleRun', 'R5Series.Single', 'def', 'toOrdinary toWeak'),
    ('R5SeriesSingleRun', 'R5Series.Single', 'thm', 'rank_pair pair graph inverse'),
    ('R5Translator', 'R5Translator', 'def', 'toOrdinary toWeak'),
    ('R5Translator', 'R5Translator', 'thm', 'EqualRank.identify forward backward inverse graph translated'),
    ('R5SeriesExitRun', 'R5Series.Exit', 'thm', 'transport'),
    ('R5SeriesGateCopy', 'R5Series.Gate', 'thm', 'copies successor'),
    ('R5SeriesOutletCopy', 'R5Series.Outlet', 'thm', 'copies empty_more'),
    ('R5SeriesAttach', 'R5Series', 'thm', 'substitution'),
    ('R5SeriesSix', 'R5Series', 'thm', 'high_val six_peak'),
    ('R5SeriesSixOrd', 'R5Series.Ord', 'thm', 'code_peak mixcode mixcols mix_first mixzero'),
    ('R5SeriesSixMatch', 'R5Series', 'thm', 'sixGate sixSub six_children six_eq'),
    ('R5SeriesSixRun', 'R5Series.Six', 'def', 'toOrdinary toWeak'),
    ('R5SeriesSixRun', 'R5Series.Six', 'thm', 'rank_pair pair graph inverse'),
    ('R5TranslatorMerge', 'R5Translator.Translation', 'def', 'merge'),
    ('R5TranslatorMerge', 'R5Translator.Translation', 'thm', 'merge_iff merge_symm_iff translated'),
    ('R5TranslatorSix', 'R5Translator', 'def', 'combined'),
    ('R5TranslatorSix', 'R5Translator', 'thm', 'combined_iff combined_inverse combined_six combined_translated'),
    ('R5SeriesLayerSolve', 'R5Series.Layer', 'thm', 'solve'),
    ('R5SeriesSevenPeak', 'R5Series', 'thm', 'seven_peak eight_peak nine_peak seven_attach eight_attach'),
    ('R5SeriesLadder', 'R5Series', 'thm', 'Ord.Vcols Ord.Vstart restore_child restore_top'),
    ('R5SeriesSeven', 'R5Series', 'thm', 'seven_trace sevenSub seven_children seven_eq'),
    ('R5SeriesLadderRun', 'R5Series.Ladder', 'def', 'toOrdinary toWeak translation'),
    ('R5SeriesLadderRun', 'R5Series.Ladder', 'thm', 'top_val readY readB pair graph inverse'),
    ('R5SeriesSevenRun', 'R5Translator', 'def', 'seven'),
    ('R5SeriesSevenRun', 'R5Series.Seven', 'thm', 'pair graph inverse'),
    ('R5SeriesGridSolve', 'R5Series.Grid', 'thm', 'solve'),
    ('R5SeriesEight', 'R5Series', 'thm', 'eight_trace eightSub eight_children eight_eq'),
    ('R5SeriesEightRun', 'R5Translator', 'def', 'eight'),
    ('R5SeriesEightRun', 'R5Series.Eight', 'thm', 'pair graph inverse'),
    ('R5TranslatorRows', 'R5Translator', 'def', 'rows'),
    ('R5TranslatorRows', 'R5Translator', 'thm', 'rows_iff rows_pair rows_inverse rows_translated'),
    ('R5SeriesRowsSolve', 'R5Series.Rows', 'thm', 'solve'),
    ('R5SeriesStairs', 'R5Series.Rows', 'thm', 'labels_inc S_width S_lines S_edge U_width U_lines U_edge'),
    ('R5SeriesRowsBound', 'R5Series.Rows', 'thm', 'lower start_upper full_upper stair_rank'),
    ('R5SeriesNine', 'R5Series', 'thm', 'Ord.Vfixed Ord.peakLive Ord.peakSup nineSub nine_children nine_zero nine_eq'),
    ('R5SeriesNineProgram', 'R5Series.Nine', 'def', 'fromY weak ordinary toOrdinary toWeak translation'),
    ('R5SeriesNineProgram', 'R5Series.Nine', 'thm', 'rank_pair y_eq b_eq readB readY pair graph inverse'),
    ('R5SeriesNineRun', 'R5Series', 'thm', 'Nine.ranks nine_strict firstPeak nine_first'),
    ('R5SeriesNineRun', 'R5Translator', 'def', 'nine'),
    ('R5SeriesNineRun', 'R5Series.NineRun', 'thm', 'pair graph inverse top first_Y first_B'),
    ('R5TranslatorNine', 'R5Translator', 'def', 'peaks'),
    ('R5TranslatorNine', 'R5Translator', 'thm', 'peaks_iff peaks_inverse peaks_pair peaks_translated peaks_child'),
    ('R5SeriesFigure', 'R5Series.Figure', 'thm', 'Shape.take Shape.trace Shape.eq'),
    ('R5SeriesFigureCopy', 'R5Series.Figure', 'thm', 'Shape.append Shape.splice Shape.step'),
    ('R5SeriesFigureInit', 'R5Series.Figure', 'thm', 'start'),
    ('R5SeriesFigureRaw', 'R5Series.Figure', 'thm', 'raw_next raw_seed good_seed Good.rank Good.pre Good.compare Good.tier'),
    ('R5SeriesFigureStep', 'R5Series.Figure', 'thm', 'Good.release Good.cut_release'),
    ('R5SeriesFigurePath', 'R5Series.Figure', 'thm', 'Reach.good Good.project Script.project Normal.pre Normal.copy Reach.normal Reach.script'),
    ('R5SeriesFigureScan', 'R5Series.Figure', 'def', 'budget run scan'),
    ('R5SeriesFigureScan', 'R5Series.Figure', 'thm', 'sound Script.bound Script.forward Script.back complete'),
    ('R5SeriesFigureRun', 'R5Series.Figure', 'def', 'toOrdinary toWeak'),
    ('R5SeriesFigureRun', 'R5Series.Figure', 'thm', 'checkedY checkedB pair graph inverse'),
    ('R5SeriesFigureRun', 'R5Translator', 'def', 'figures'),
    ('R5SeriesFigureJoin', 'R5Series.Figure', 'thm', 'Last.info Last.weak Last.ordinary'),
    ('R5SeriesFigureSearch', 'R5Series.Figure.Edge', 'thm', 'sound select matchY matchB'),
    ('R5SeriesFigureBoundary', 'R5Series.Figure', 'thm', 'Good.boundary'),
    ('R5SeriesFigurePrevious', 'R5Series.Figure', 'thm', 'seed_pivot Reach.adjacent twos_path'),
    ('R5SeriesFigureEdge', 'R5Series.Figure', 'thm', 'Last.rank Last.zero Edge.Output.rank Edge.pair Edge.graph Edge.inverse'),
    ('R5SeriesFigureEdge', 'R5Translator', 'def', 'figureEdge figuresPlus'),
    ('R5SeriesFigurePlus', 'R5Series.Figure', 'thm', 'plus_graph plus_inverse Domain.pair Reach.all Reach.sub Reach.children grandchildren second third'),
    ('R5TranslatorOrbit', 'R5Translator', 'def', 'orbit'),
    ('R5TranslatorOrbit', 'R5Translator', 'thm', 'orbit_iff orbit_inverse orbit_translated'),
    ('R5TranslatorOrbit', 'R5Translator.Orbit', 'thm', 'exact_of program native node wide base fromY fromB first second children all_second second_width all_third'),
    ('R5SeriesFigureAdjacent', 'R5Series.Figure.Digit', 'thm', 'adjacent'),
    ('R5SeriesFigureDepth', 'R5Series.Figure.Digit', 'thm', 'down Branch.of_reach'),
    ('R5SeriesFigureDifference', 'R5Series.Figure.Digit', 'thm', 'base_diff by_height formula'),
    ('R5SeriesFigureDecode', 'R5Series.Figure.Digit', 'thm', 'char_header read_column digits_eq decode_eq'),
    ('R5SeriesFigureDecode', 'R5Series.Figure.Digit', 'def', 'decode'),
    ('R5SeriesFigureProjection', 'R5Series.Figure.Project', 'thm', 'scanB_eq runB_eq accept_iff'),
    ('R5SeriesFigureDirect', 'R5Series.Figure.Direct', 'thm', 'scan_eq run_eq forward back graph inverse'),
    ('R5SeriesFigureDirect', 'R5Translator', 'thm', 'figuresDirect_eq'),
    ('R5SeriesFigureMaps', 'R5Series.Figure.Affine', 'thm', 'align'),
    ('R5SeriesFigureOffset', 'R5Series.Figure.Affine', 'thm', 'reduce twin base'),
    ('R5SeriesFigureTranslate', 'R5Series.Figure.Affine', 'thm', 'aligned translate'),
    ('R5SeriesFigureRepeat', 'R5Series.Figure.Affine', 'thm', 'parent_copy size header two shifted_root'),
    ('R5SeriesFigureAffine', 'R5Series.Figure.Affine', 'thm', 'shifted step_eq build_eq'),
    ('R5SeriesFigureEdgeRun', 'R5Series.Figure.FastEdge', 'thm', 'forward back'),
    ('R5SeriesFigureFast', 'R5Translator', 'thm', 'figureEdgeDirect_eq figuresFast_eq'),
    ('R5SeriesFigureFast', 'R5Translator', 'def', 'figuresFast'),
    ('R5SeriesFigureFast', 'R5Series.Figure.Fast', 'thm', 'full_graph full_inverse full_pair'),
    ('R5TranslatorDirect', 'R5Translator', 'def', 'direct'),
    ('R5TranslatorDirect', 'R5Translator', 'thm', 'direct_iff direct_inverse direct_eq direct_translated direct_pair depth'),
    ('R5SeriesFigureBridge', 'R5Series.Figure.Nest', 'thm', 'Bridge.rank Bridge.take Bridge.copy Bridge.descend'),
    ('R5SeriesFigureLevel', 'R5Series.Figure.Nest', 'thm', 'Level.upper Level.rank Matched.rank Matched.header of_reach Bridge.identify Bridge.send'),
    ('R5SeriesFigureHost', 'R5Series.Figure.Nest', 'thm', 'host Host.fixed Host.level Host.bridge'),
    ('R5SeriesFigureMount', 'R5Series.Figure.Nest', 'thm', 'mount_code Host.next_code Host.place Host.result'),
    ('R5SeriesFigureInject', 'R5Series.Figure.Nest', 'thm', 'Host.word Host.digit Host.mount rank_lt insert'),
    ('R5SeriesFigureInject', 'R5Series.Figure.Nest', 'def', 'plug'),
    ('R5SeriesFigurePeel', 'R5Series.Figure.Nest', 'thm', 'measure undo_B pull_B undo_Y pull_Y'),
    ('R5SeriesFigureNest', 'R5Series.Figure.Nest', 'thm', 'Inside.matched Inside.rank repeat_eq strict boundary of_domain repeats'),
    ('R5SeriesFigureReader', 'R5Series.Figure.Nest', 'def', 'Reader.parse Reader.run'),
    ('R5SeriesFigureParse', 'R5Series.Figure.Nest.Reader', 'thm', 'sound recover complete run_graph'),
    ('R5SeriesFigureRunNest', 'R5Series.Figure.Nest', 'thm', 'graph inverse pair extend extend_back'),
    ('R5SeriesFigureRunNest', 'R5Series.Figure.Nest', 'def', 'toOrdinary toWeak'),
    ('R5SeriesFigureRunNest', 'R5Translator', 'def', 'nested'),
    ('R5SeriesFigureWider', 'R5Series.Figure.Nest', 'thm', 'first First.not_reach First.divides above_J extra'),
    ('R5SeriesFigureInfinite', 'R5Series.Figure.Nest', 'thm', 'base_last infinite added new_pairs'),
    ('R5TranslatorOutside', 'R5Translator.Outside', 'thm', 'shape program single nine seven six covered intersection'),
    ('R5TranslatorNested', 'R5Translator', 'def', 'extended Added'),
    ('R5TranslatorNested', 'R5Translator', 'thm', 'extended_iff extended_inverse extended_translated extended_pair retains added_iff new_inputs larger'),
]
ONLY_PROPEXT = {'R5Series.Figure.Nest.plug'} | {'R5HighIntegrate.' + n for n in ('toOrdinary', 'index', 'toWeak', 'index_L')}
ROOTS = [(m, ns + '.' + n, kind) for m, ns, kind, names in GROUPS for n in names.split()]
NO_AXIOMS = {'R5Series.Figure.budget', 'R5Series.Nine.fromY', 'R5Series.Nine.ordinary'}
NO_CHOICE = {'R5Series.Figure.Nest.Reader.parse', 'R5Series.Figure.Nest.Reader.run', 'R5Translator.Outside.nine', 'R5Series.Figure.Digit.decode', 'R5Series.Rows.labels_inc'} | {'R5TriProbe.' + n for n in ('follow_cons', 'length', 'code_L')} | {
    'R5TriAnchor.peak_step', 'R5TriAnchor.anchor_step', 'R5Series.Program.ordinary'}

# Only these compiler-generated partial implementations may be omitted by
# Replay.lean. No exceptions are made in any proof closure.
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
        if not re.fullmatch(r'[A-Za-z]\w*(?:\.[A-Za-z]\w*)*', name) or name in files or path.is_symlink():
            raise SystemExit(f'Invalid or duplicate module {path}')
        if path != PROOF / (name.replace('.', '/') + '.lean'):
            raise SystemExit(f'Invalid module path {path}')
        code = path.read_bytes()
        manifest.append(f'{hashlib.sha256(code).hexdigest()}  {path.as_posix()}')
        if re.search(rb'\b(sorry|sorryAx|axiom|unsafe|native_decide|admit)\b', code):
            raise SystemExit(f'Forbidden token in {path}')
        files[name] = path
    if (len(files) != 1188 or sum(n.startswith('R5Translator') for n in files) != 9 or 'R5Translator' not in files or sum(n.startswith('R5Series') for n in files) != 121 or sum(n.startswith('R5High') for n in files) != 247 or sum(n.startswith('R5Point') for n in files) != 30 or sum(n.startswith('R5Tri') for n in files) != 82 or
            sum(n.startswith('OrdinalBridge.') for n in files) != 7):
        raise SystemExit('Expected 699 original modules (seven OrdinalBridge) and 82 R5Tri modules plus 247 high-level comparison modules, 30 point modules plus 121 series modules and 9 translator modules')
    if len({n for _, n, _ in ROOTS}) != 556 or any(m not in files for m, _, _ in ROOTS):
        raise SystemExit('Incomplete proof root inventory')
    data = ('\n'.join(manifest) + '\n').encode()
    if data != Path('PROOF.sha256').read_bytes():
        raise SystemExit('Proof sources differ from PROOF.sha256')
    return files, data


def environment(files, lock):
    if hashlib.sha256(REPLAY.read_bytes()).hexdigest() != lock['replaySHA256']:
        raise SystemExit('Replay.lean differs from upstream lock')
    if (UPSTREAM / 'upstream-modules.txt').read_text().splitlines() != sorted(lock['modules']):
        raise SystemExit('Upstream inventory differs from lock')
    for name in lock['modules']:
        if name in files or not (UPSTREAM / (name.replace('.', '/') + '.olean')).is_file():
            raise SystemExit(f'Conflicting or missing upstream module {name}')
    libs = [Path(p).resolve() for p in os.environ.get('LIBS', '').split(os.pathsep) if p]
    if not libs or not all(p.is_dir() for p in libs):
        raise SystemExit('Set LIBS to the external libraries first')
    for base in [UPSTREAM, *libs]:
        for name in files:
            obj = base / (name.replace('.', '/') + '.olean')
            if obj.exists():
                raise SystemExit(f'Stale Proof object in input search path: {obj}')
    for dest in [OUT, CHECK]:
        if dest.is_symlink() or os.pathsep in str(dest.resolve()):
            raise SystemExit(f'Invalid output directory {dest}')
        dest.mkdir(exist_ok=True)
        if any(dest.iterdir()):
            raise SystemExit(f'Use a new or empty directory for {dest}')
    env = os.environ.copy()
    env.pop('LEAN_SRC_PATH', None)
    env['LEAN_PATH'] = os.pathsep.join(str(p.resolve()) for p in [OUT, UPSTREAM, *libs])
    return env


def dependencies(lean, env, files, lock):
    headers = subprocess.check_output([lean, '--deps-json', '--stdin'], env=env, text=True,
                                      input=''.join(f'{p}\n' for p in files.values()))
    graph = {}
    for name, header in zip(files, json.loads(headers)['imports'], strict=True):
        if header['errors']:
            raise SystemExit(f"Invalid imports {name}: {header['errors']}")
        deps = {i['module'] for i in header['result']['imports']}
        for dep in deps - files.keys() - lock['modules'].keys():
            if dep.split('.')[0] not in EXTERNAL | {'Init', 'Std', 'Lean'}:
                raise SystemExit(f'Unlocked import {name} -> {dep}')
        graph[name] = sorted(deps & files.keys())
    order = list(TopologicalSorter(graph).static_order())
    depth = dict.fromkeys(order, 0)
    for name in reversed(order):
        for dep in graph[name]:
            depth[dep] = max(depth[dep], depth[name] + 1)
    return graph, depth


def run(lean, env, args, log, cwd=None):
    with log.open('w') as stream:
        result = subprocess.run([lean, *STRICT, *args], env=env, cwd=cwd,
                                stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        raise SystemExit(f'Lean failed ({result.returncode}), see {log}\n' + log.read_text()[-3000:])
    return log.read_text().splitlines()


def compile_all(lean, env, files, graph, depth, jobs):
    logs = CHECK / 'compile'
    logs.mkdir()

    def compile_one(name):
        path = files[name]
        obj = OUT / path.relative_to(PROOF).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        if obj.exists():
            raise SystemExit(f'Unexpected existing compiler output {obj}')
        run(lean, env, ['-R', PROOF, '-o', obj, path], logs / (name + '.log'))
        if not obj.is_file():
            raise SystemExit(f'Missing compiler output {obj}')

    scheduler = TopologicalSorter(graph)
    scheduler.prepare()
    ready, pending, done = [], {}, 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while scheduler.is_active():
            for name in scheduler.get_ready():
                heapq.heappush(ready, (-depth[name], name))
            while ready and len(pending) < jobs:
                _, name = heapq.heappop(ready)
                pending[pool.submit(compile_one, name)] = name
            for future in wait(pending, return_when=FIRST_COMPLETED).done:
                future.result()
                scheduler.done(pending.pop(future))
                done += 1
                if done % 50 == 0 or done == len(files):
                    print(f'Compiled {done}/{len(files)}', flush=True)


def audit(lean, env, modules):
    log = CHECK / 'audit.log'
    script = Path('scripts/Audit.lean.in').read_text()
    script = script.replace('-- MODULE_IMPORTS', '\n'.join('import ' + m for m in modules))
    script = script.replace('-- MODULE_NAMES', ', '.join('`' + m for m in modules))
    script += ''.join(f'\n#check @{n}\n#print axioms {n}\n' for _, n, _ in ROOTS)
    audit_file = CHECK / 'Audit.lean'
    audit_file.write_text(script)
    lines = run(lean, env, [audit_file], log)
    if sorted(s for s in lines if s.startswith('runtime ')) != sorted(
            f'runtime {m} {n}' for m, n in EXPECTED):
        raise SystemExit(f'Unexpected runtime implementations, see {log}')
    for _, name, _ in ROOTS:
        axioms = ('propext' if name in ONLY_PROPEXT else 'propext, Quot.sound' if name in NO_CHOICE
                  else 'propext, Classical.choice, Quot.sound')
        expected = f"'{name}' depends on axioms: [{axioms}]"
        if name in NO_AXIOMS:
            expected = f"'{name}' does not depend on any axioms"
        if lines.count(expected) != 1:
            raise SystemExit(f'Unexpected axioms for {name}, see {log}')
        print(expected)
    summary = next((re.fullmatch(rf'Axiom audit passed for ([1-9]\d*) records, ([1-9]\d*) '
                                 rf'unique declarations across {len(modules)} modules', s)
                    for s in lines if s.startswith('Axiom audit passed')), None)
    if not summary:
        raise SystemExit(f'Incomplete axiom audit, see {log}')
    print(summary[0], flush=True)
    repeated = [s for s in lines if s.startswith('duplicate ')]
    if len(repeated) != int(summary[1]) - int(summary[2]):
        raise SystemExit('Inconsistent duplicate count')
    print(f'Duplicate records checked: {len(repeated)}', flush=True)

    log = CHECK / 'replay.log'
    lines = run(lean, env, ['--run', REPLAY, *modules], log)
    omitted = [f'outside kernel replay (unsafe or partial): {n}' for _, n in EXPECTED]
    if (sorted(lines[:-2]) != sorted(omitted) or len(lines) != len(omitted) + 2 or
            lines[-2] != f'{len(modules)} modules, {summary[2]} unique declarations, '
                         f'{len(omitted)} unsafe or partial' or
            lines[-1] != 'joint kernel replay complete'):
        raise SystemExit(f'Unexpected joint replay result, see {log}')
    print(*lines[-2:], sep='\n', flush=True)

    closure = CHECK / 'R5EqualityClosure.lean'
    script = Path('scripts/R5EqualityClosure.lean.in').read_text()
    entries = ',\n    '.join(f'(`{m}, `{n}, "{kind}")' for m, n, kind in ROOTS)
    closure.write_text(script.replace('-- ROOTS', entries))
    log = CHECK / 'closure.log'
    lines = run(lean, env, ['--run', closure.name], log, cwd=CHECK)
    if ([s.split()[0] for s in lines if s.startswith('root=')] != ['root=' + n for _, n, _ in ROOTS]
            or not any(s.startswith('empty_imports=0 ') for s in lines)
            or not any(re.fullmatch(r'endpoint kernel replay complete: types=[1-9]\d* '
                                     r'values=[1-9]\d* unsafe_or_partial=0', s) for s in lines)
            or not any(s.startswith('address supplement replay complete: additional=') for s in lines)
            or not re.fullmatch(r'combined kernel replay complete: types=[1-9]\d* '
                                r'values=[1-9]\d* unsafe_or_partial=0', lines[-1])):
        raise SystemExit(f'Incomplete proof replay, see {log}')
    print(*lines, sep='\n', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-j', '--jobs', type=int, default=1, help='parallel module builds')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('jobs must be positive')
    prefix = subprocess.check_output(['lean', '--print-prefix'], text=True).strip()
    lean = Path(prefix).resolve() / 'bin' / 'lean'
    lock = json.loads(Path('scripts/upstream-lock.json').read_bytes())
    if subprocess.check_output([lean, '--short-version'], text=True).strip() != '4.33.1' or lock['lean'] != '4.33.1':
        parser.error('Lean 4.33.1 required')
    files, manifest = sources()
    env = environment(files, lock)
    print(f'Lean 4.33.1, PROOF.sha256 digest {hashlib.sha256(manifest).hexdigest()}', flush=True)
    graph, depth = dependencies(lean, env, files, lock)
    compile_all(lean, env, files, graph, depth, args.jobs)
    audit(lean, env, sorted(files))
    if sources() != (files, manifest):
        raise SystemExit('Source list changed during verification')
    print(f'Verification complete. Logs and proof graph in {CHECK}')


if __name__ == '__main__':
    main()
