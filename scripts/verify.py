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
    ('R5SeriesFigureActive', 'R5Series.Figure.Nest.Bridge', 'thm', 'transfer'),
    ('R5SeriesFigureActive', 'R5Series.Figure.Nest', 'thm', 'plug_next'),
    ('R5SeriesFigureVertical', 'R5Series.Figure.Nest.Vertical', 'thm', 'rank'),
    ('R5SeriesFigurePower', 'R5Series.Figure.Nest.Power', 'thm', 'children lower next_code'),
    ('R5SeriesFigureBase', 'R5Series.Figure.Nest.Power.Bar', 'thm', 'rank'),
    ('R5SeriesFigureRaise', 'R5Series.Figure.Nest.Power', 'thm', 'successor'),
    ('R5SeriesFigureCarry', 'R5Series.Figure.Nest.Power', 'thm', 'join_next next_active'),
    ('R5SeriesFigureCarry', 'R5Series.Figure.Nest.Vertical', 'thm', 'transfer'),
    ('R5SeriesFigureFive', 'R5Series.Figure.Nest.Power', 'thm', 'cap_child'),
    ('R5SeriesFigureLoops', 'R5Series.Figure.Nest.Block', 'thm', 'power_children rank'),
    ('R5SeriesFigureLoops', 'R5Series.Figure.Nest.Inside', 'thm', 'children'),
    ('R5SeriesFigureUndo', 'R5Series.Figure.Nest.Local', 'thm', 'columns'),
    ('R5SeriesFigureBlockProof', 'R5Series.Figure.Nest.Board', 'thm', 'complete initial run_graph'),
    ('R5SeriesFigureRunBlock', 'R5Series.Figure.Nest.Block', 'thm', 'children graph inverse pair'),
    ('R5SeriesFigureRunBlock', 'R5Translator', 'def', 'blocks'),
    ('R5SeriesFigureFree', 'R5Series.Figure.Nest', 'thm', 'source_step'),
    ('R5SeriesFigureOutside', 'R5Series.Figure.Nest', 'thm', 'cap_excluded row_excluded source_pairs strict_source strict_step'),
    ('R5SeriesFigureFloor', 'R5Series.Figure.Nest.Floor', 'thm', 'lower'),
    ('R5SeriesFigureLand', 'R5Series.Figure.Nest.Floor', 'thm', 'first strict'),
    ('R5SeriesFigureSharp', 'R5Series.Figure.Nest', 'thm', 'last_zero necessary optimal row_zeros sharp'),
    ('R5SeriesFigureTail', 'R5Series.Figure.Nest.Floor', 'thm', 'correct'),
    ('R5SeriesFigureBundle', 'R5Series.Figure.Nest.Floor.Bundle', 'thm', 'rank'),
    ('R5SeriesFigureBundle', 'R5Series.Figure.Nest.Floor.View', 'thm', 'run_graph'),
    ('R5SeriesFigureStems', 'R5Series.Figure.Nest.Floor', 'thm', 'correction full_graph graph inverse optimal pair'),
    ('R5SeriesFigureStems', 'R5Translator', 'def', 'stems terminal'),
    ('R5SeriesFigureStemsStrict', 'R5Series.Figure.Nest.Floor', 'thm', 'common_many common_single exactly many_zero only'),
    ('R5SeriesFigureAnyDigit', 'R5Series.Figure.All', 'thm', 'column formula initial'),
    ('R5SeriesFigureAnyDigit', 'R5Series.Figure.All', 'def', 'decode'),
    ('R5SeriesFigureAnyChild', 'R5Series.Figure.All.Bare', 'thm', 'child'),
    ('R5SeriesFigureAnyChild', 'R5Series.Figure.All.Stem', 'thm', 'step'),
    ('R5SeriesFigureAnyLex', 'R5Series.Figure.All', 'thm', 'column_lt prior_iff rank_prior split'),
    ('R5SeriesFigureAnyFan', 'R5Series.Figure.All.Fan', 'thm', 'bound initial same'),
    ('R5SeriesFigureAnyFan', 'R5Series.Figure.All', 'thm', 'upper'),
    ('R5SeriesFigureAnyDrop', 'R5Series.Figure.All.Here', 'thm', 'next'),
    ('R5SeriesFigureAnyOrd', 'R5Series.Figure.All.Double', 'thm', 'bound'),
    ('R5SeriesFigureAnyOrd', 'R5Series.Figure.All', 'thm', 'bounds same'),
    ('R5SeriesFigureAnyScan', 'R5Series.Figure.All', 'thm', 'complete step'),
    ('R5SeriesFigureAnyRun', 'R5Series.Figure.All', 'thm', 'accept_iff exact_B graph inverse ordinary_iff pair'),
    ('R5SeriesFigureAnyRun', 'R5Translator', 'def', 'doubles'),
    ('R5SeriesFigureAnyWeak', 'R5Series.Figure.All.Fan', 'thm', 'coverY'),
    ('R5SeriesFigureAnyWeak', 'R5Series.Figure.All.Word', 'thm', 'bound'),
    ('R5SeriesFigureAnyGap', 'R5Series.Figure.All', 'thm', 'gap_transfer stepY'),
    ('R5SeriesFigureAnyWords', 'R5Series.Figure.All', 'thm', 'exact_Y paired_iff step_check weak_iff'),
    ('R5SeriesFigureAnySecond', 'R5Series.Figure.All.Scene', 'thm', 'covers'),
    ('R5SeriesFigureAnySecond', 'R5Series.Figure.All', 'thm', 'gap_step'),
    ('R5SeriesFigureAnyRead', 'R5Series.Figure.All', 'def', 'checks encode'),
    ('R5SeriesFigureAnyRead', 'R5Series.Figure.All', 'thm', 'checks_iff columns numeric'),
    ('R5SeriesFigureAnyOld', 'R5Series.Figure.All', 'thm', 'common new_pair'),
    ('R5SeriesFigureAnyNew', 'R5Series.Figure.All', 'thm', 'extra new_pairs'),
    ('R5SeriesFigureGate', 'R5Series.Figure.Gate.Band', 'thm', 'bound'),
    ('R5SeriesFigureGate', 'R5Series.Figure.Gate', 'thm', 'band_iff'),
    ('R5SeriesFigureWindow', 'R5Series.Figure.Gate.Roof', 'thm', 'first_num floor_digit positive'),
    ('R5SeriesFigureWindow', 'R5Series.Figure.Gate.Window', 'thm', 'positive'),
    ('R5SeriesFigureGateOrd', 'R5Series.Figure.Gate', 'thm', 'under_first'),
    ('R5SeriesFigureGateBoth', 'R5Series.Figure.Gate.Window', 'thm', 'column floor_eq unique'),
    ('R5SeriesFigureGateBoth', 'R5Series.Figure.Gate', 'thm', 'decomposition'),
    ('R5SeriesFigureGateEnd', 'R5Series.Figure.Gate.End', 'thm', 'rank window'),
    ('R5SeriesFigureGateEnd', 'R5Series.Figure.Gate', 'thm', 'left_iff right_iff'),
    ('R5SeriesFigureGateRead', 'R5Series.Figure.Gate.View', 'thm', 'graph'),
    ('R5SeriesFigureGateRun', 'R5Series.Figure.Gate.Domain', 'thm', 'rank'),
    ('R5SeriesFigureGateRun', 'R5Series.Figure.Gate.End', 'thm', 'children'),
    ('R5SeriesFigureGateRun', 'R5Series.Figure.Gate.Window', 'thm', 'paired'),
    ('R5SeriesFigureGateRun', 'R5Series.Figure.Gate', 'thm', 'exact_B exact_Y full_graph graph inverse pair'),
    ('R5SeriesFigureGateRun', 'R5Translator', 'def', 'gates lanes'),
    ('R5SeriesFigureGateIndex', 'R5Series.Figure.Gate', 'thm', 'full_iff gap_iff'),
    ('R5SeriesFigureGateOld', 'R5Series.Figure.Gate.End', 'thm', 'common excludes'),
    ('R5SeriesFigureGateNew', 'R5Series.Figure.Gate', 'thm', 'example_end excluded new_pairs'),
    ('R5SeriesFigureAnchor', 'R5Series.Figure.Gate.Anchor', 'thm', 'next_code'),
    ('R5SeriesFigureAnchorMove', 'R5Series.Figure.Gate.Move', 'thm', 'lower'),
    ('R5SeriesFigureAnchorSlot', 'R5Series.Figure.Gate.Index', 'thm', 'equal'),
    ('R5SeriesFigureAnchorSlot', 'R5Series.Figure.Gate', 'thm', 'root_positive'),
    ('R5SeriesFigureAnchorCover', 'R5Series.Figure.Gate.Anchor', 'thm', 'positive'),
    ('R5SeriesFigureAnchorBound', 'R5Series.Figure.Gate.Window', 'thm', 'test'),
    ('R5SeriesFigureAnchorBound', 'R5Series.Figure.Gate', 'thm', 'attached_lower port_bound'),
    ('R5SeriesFigureAnchorOpen', 'R5Series.Figure.Gate.Occupied', 'thm', 'window'),
    ('R5SeriesFigureAnchorSpan', 'R5Series.Figure.Gate.Occupied', 'thm', 'whole'),
    ('R5SeriesFigureAnchorSpan', 'R5Series.Figure.Gate.Window', 'thm', 'dissect threshold'),
    ('R5SeriesFigureAnchorSpan', 'R5Series.Figure.Gate', 'thm', 'small_iff'),
    ('R5SeriesFigureAnchorRead', 'R5Series.Figure.Gate.Window', 'thm', 'complete'),
    ('R5SeriesFigureAnchorBump', 'R5Series.Figure.Gate', 'thm', 'short_unit'),
    ('R5SeriesFigureAnchorParts', 'R5Series.Figure.Gate.Piece', 'thm', 'equal'),
    ('R5SeriesFigureAnchorParts', 'R5Series.Figure.Gate.Reader', 'thm', 'block_pair'),
    ('R5SeriesFigureAnchorComplete', 'R5Series.Figure.Gate.Reader', 'thm', 'complete graph initial inner_graph'),
    ('R5SeriesFigureAnchorRun', 'R5Series.Figure.Gate.Piece', 'thm', 'graph inverse pair'),
    ('R5SeriesFigureAnchorRun', 'R5Series.Figure.Gate.Window', 'thm', 'exact exactB exactY'),
    ('R5SeriesFigureAnchorRun', 'R5Series.Figure.Gate', 'thm', 'success_iff'),
    ('R5SeriesFigureAnchorRun', 'R5Translator', 'def', 'ports'),
    ('R5SeriesFigureAnchorOld', 'R5Series.Figure.Gate.Roof', 'thm', 'lower'),
    ('R5SeriesFigureAnchorOld', 'R5Series.Figure.Gate', 'thm', 'inherits unit_value'),
    ('R5SeriesFigureAnchorNew', 'R5Series.Figure.Gate.Index', 'thm', 'positive'),
    ('R5SeriesFigureAnchorNew', 'R5Series.Figure.Gate', 'thm', 'bump_not_unit'),
    ('R5SeriesFigureAnchorStack', 'R5Series.Figure.Gate', 'thm', 'family recover_stack stack_pairs'),
    ('R5GlobalMove', 'R5Global.Free', 'thm', 'step unique'),
    ('R5GlobalAdd', 'R5Global.RoomB', 'thm', 'rank'),
    ('R5GlobalAdd', 'R5Global.WeakRoom', 'thm', 'rank'),
    ('R5GlobalRoom', 'R5Global', 'thm', 'generated_lower generated_step'),
    ('R5GlobalInterval', 'R5Global.Head', 'thm', 'rank'),
    ('R5GlobalJoin', 'R5Global.Support', 'thm', 'bpart_iff ypart_iff'),
    ('R5GlobalSucc', 'R5Global', 'thm', 'succ_iff successor'),
    ('R5GlobalEnd', 'R5Global', 'thm', 'cap_rank endB_iff endY_iff'),
    ('R5GlobalRun', 'R5Global.Support', 'thm', 'complete graph next pair'),
    ('R5GlobalHeads', 'R5Global', 'thm', 'heads_iff seed_graph seed_inverse'),
    ('R5Global', 'R5Global', 'thm', 'graph inverse limit pair'),
    ('R5GlobalWeak', 'R5Global', 'thm', 'support_step'),
    ('R5GlobalFactor', 'R5Global', 'thm', 'atom_iff first_one positive split_one'),
    ('R5GlobalTotal', 'R5Global.Support', 'thm', 'total'),
    ('R5GlobalNest', 'R5Global.Nested', 'thm', 'graph heads_iff inverse limit pair upper'),
    ('R5GlobalSplice', 'R5Global.Ordinary', 'thm', 'limited'),
    ('R5GlobalCarry', 'R5Global.Ordinary', 'thm', 'first'),
    ('R5GlobalPrincipal', 'R5Global.Ordinary', 'thm', 'boundary clean_iff first_blank positive'),
    ('R5GlobalAtom', 'R5Global.Closure', 'thm', 'atom_graph complete power_graph step'),
    ('R5GlobalAtom', 'R5Global', 'thm', 'head_iff'),
    ('R5GlobalClosure', 'R5Global.Closure', 'thm', 'covers graph only only_power pair total_iff'),
    ('R5GlobalCore', 'R5Global.Closure', 'thm', 'coreB_iff core_iff one_iff'),
    ('R5GlobalReduction', 'R5Global.Closure', 'thm', 'solves_iff total_back'),
    ('R5GlobalReduction', 'R5Global.Combined', 'thm', 'graph inverse pair'),
    ('R5GlobalPowerSpan', 'R5Global.Power.Span', 'thm', 'rank'),
    ('R5GlobalPowerWord', 'R5Global.Power', 'thm', 'lower'),
    ('R5GlobalPowerWeak', 'R5Global.Power', 'thm', 'test'),
    ('R5GlobalPowerOrd', 'R5Global.Power', 'thm', 'clean_child'),
    ('R5GlobalPowerRead', 'R5Global.Power', 'thm', 'backward_iff forward_iff'),
    ('R5GlobalPowerRun', 'R5Global.Power', 'thm', 'complete graph pair power_graph rank step'),
    ('R5GlobalPowerReduce', 'R5Global.Power', 'thm', 'complete_atom image_core only seed_window strict total_iff'),
    ('R5GlobalPowerBack', 'R5Global.Power', 'thm', 'image_iff narrow_iff solves_iff total_back window_iff'),
    ('R5GlobalPowerFamily', 'R5Global.Power', 'thm', 'core family inherited'),
    ('R5GlobalPowerSkip', 'R5Global.Power', 'thm', 'new_pairs proper'),
    ('R5GlobalLevel', 'R5Global.Level.Slice', 'thm', 'bound rank'),
    ('R5GlobalLevel', 'R5Global.Level', 'thm', 'bounded equal same_K unique'),
    ('R5GlobalLevelOrd', 'R5Global.Level', 'thm', 'paired recover'),
    ('R5GlobalLevelRead', 'R5Global.Level', 'thm', 'first_block testB threshold'),
    ('R5GlobalLevelTest', 'R5Global.Level', 'thm', 'strictB total totalB'),
    ('R5ExpShift', 'R5Global.Exponents.Shift', 'thm', 'rank'),
    ('R5SeriesFigureZeroPower', 'R5Series.Figure.Gate.Zero', 'thm', 'lower'),
    ('R5SeriesFigureZeroLink', 'R5Series.Figure.Gate.Zero', 'thm', 'clean_iff clear_iff'),
    ('R5SeriesFigureZeroPrincipal', 'R5Series.Figure.Gate.Zero', 'thm', 'cover ordinary_iff principal_iff split_two'),
    ('R5SeriesFigureZeroFactor', 'R5Series.Figure.Gate.Zero', 'thm', 'add_rank'),
    ('R5SeriesFigureZeroWhole', 'R5Series.Figure.Gate.Zero', 'thm', 'whole_rank'),
    ('R5SeriesFigureZeroRange', 'R5Series.Figure.Gate.Zero.Image', 'thm', 'window'),
    ('R5SeriesFigureZeroRange', 'R5Series.Figure.Gate.Zero', 'thm', 'whole_iff whole_ordinary window_iff'),
    ('R5SeriesFigureZeroRead', 'R5Series.Figure.Gate.Zero', 'thm', 'first'),
    ('R5SeriesFigureZeroPartition', 'R5Series.Figure.Gate.Zero', 'thm', 'occupied_iff split'),
    ('R5SeriesFigureZeroForms', 'R5Series.Figure.Gate.Zero', 'thm', 'bump_rank fits_unit plus_unit'),
    ('R5SeriesFigureZeroTop', 'R5Series.Figure.Gate.Zero.Top', 'thm', 'rank'),
    ('R5SeriesFigureZeroTop', 'R5Series.Figure.Gate.Zero', 'thm', 'check_iff'),
    ('R5SeriesFigureZeroParse', 'R5Series.Figure.Gate.Zero.Side', 'thm', 'basic_iff combine_sound'),
    ('R5SeriesFigureZeroComplete', 'R5Series.Figure.Gate.Zero.Side', 'thm', 'complete graph inner_iff missed_next top_complete'),
    ('R5SeriesFigureZeroRun', 'R5Series.Figure.Gate.Zero.Top', 'thm', 'pair'),
    ('R5SeriesFigureZeroRun', 'R5Series.Figure.Gate.Zero', 'thm', 'extends_ports graph inverse positive_exact success_iff zero_exact'),
    ('R5SeriesFigureZeroRun', 'R5Translator', 'def', 'chambers'),
    ('R5SeriesFigureZeroNew', 'R5Series.Figure.Gate.Zero', 'thm', 'added examples family tower_form under_unit'),
    ('R5SeriesFigureZeroLocate', 'R5Series.Figure.Gate.Zero.Located', 'thm', 'complete'),
    ('R5SeriesFigureZeroLocate', 'R5Series.Figure.Gate.Zero', 'thm', 'lift_window'),
    ('R5SeriesFigureZeroCore', 'R5Series.Figure.Gate.Zero', 'thm', 'classify test'),
    ('R5SeriesFigureZeroTotal', 'R5Series.Figure.Gate.Zero', 'thm', 'closed ordinary_success total totalB weak_success'),
    ('R5SeriesFigureFall', 'R5Series.Figure.Gate.Fall.Over', 'thm', 'lower same'),
    ('R5SeriesFigureFall', 'R5Series.Figure.Gate.Fall', 'thm', 'front_column'),
    ('R5SeriesFigureFallBase', 'R5Series.Figure.Gate.Fall', 'thm', 'floor'),
    ('R5SeriesFigureFallFour', 'R5Series.Figure.Gate.Fall.Base', 'thm', 'step'),
    ('R5SeriesFigureFallFour', 'R5Series.Figure.Gate.Fall.Floor', 'thm', 'rank'),
    ('R5SeriesFigureFallFour', 'R5Series.Figure.Gate.Fall.Step', 'thm', 'rank'),
    ('R5SeriesFigureFallFour', 'R5Series.Figure.Gate.Fall', 'thm', 'lower'),
    ('R5SeriesFigureFallOrd', 'R5Series.Figure.Gate.Fall.Step', 'thm', 'child_code'),
    ('R5SeriesFigureFallOrd', 'R5Series.Figure.Gate.Fall', 'thm', 'ordinary_rank'),
    ('R5SeriesFigureFallWhole', 'R5Series.Figure.Gate.Fall.Floor', 'thm', 'step'),
    ('R5SeriesFigureFallWhole', 'R5Series.Figure.Gate.Fall.Step', 'thm', 'whole'),
    ('R5SeriesFigureFallVertical', 'R5Series.Figure.Gate.Fall.Step', 'thm', 'equal local_rank'),
    ('R5SeriesFigureFallRange', 'R5Series.Figure.Gate.Fall', 'thm', 'raised_iff whole_iff'),
    ('R5SeriesFigureFallSpan', 'R5Series.Figure.Gate.Fall.Mark', 'thm', 'limit window'),
    ('R5SeriesFigureFallRead', 'R5Series.Figure.Gate.Fall', 'thm', 'un_whole'),
    ('R5SeriesFigureFallForms', 'R5Series.Figure.Gate.Fall', 'thm', 'closed'),
    ('R5SeriesFigureFallParse', 'R5Series.Figure.Gate.Fall.Side', 'thm', 'combine_sound step_sound'),
    ('R5SeriesFigureFallLoad', 'R5Series.Figure.Gate.Fall.Side', 'thm', 'lower_ok missed_next port_next'),
    ('R5SeriesFigureFallComplete', 'R5Series.Figure.Gate.Fall.Side', 'thm', 'complete graph inner_iff top_complete'),
    ('R5SeriesFigureFallRun', 'R5Series.Figure.Gate.Fall.Shape', 'thm', 'pair'),
    ('R5SeriesFigureFallRun', 'R5Series.Figure.Gate.Fall', 'thm', 'added_four added_whole extends_chambers graph inverse ordinary_success success_iff weak_success'),
    ('R5SeriesFigureFallRun', 'R5Translator', 'def', 'falls'),
    ('R5SeriesFigureFallDissect', 'R5Series.Figure.Gate.Fall', 'thm', 'dissect lower_slice'),
    ('R5SeriesFigureFallCore', 'R5Series.Figure.Gate.Fall', 'thm', 'strict test'),
    ('R5SeriesFigureFallTotal', 'R5Series.Figure.Gate.Fall', 'thm', 'shape_closed total totalB'),
    ('R5SeriesFigureFallExact', 'R5Series.Figure.Gate.Fall', 'thm', 'positive_exact zero_exact'),
    ('R5SeriesFigureFallFamily', 'R5Series.Figure.Gate.Fall', 'thm', 'examples family initial'),
    ('R5SeriesFigureFallDirect', 'R5Series.Figure.Gate.Fall', 'thm', 'directB_eq directBase_eq direct_eq direct_pairs'),
    ('R5SeriesFigureWave', 'R5Series.Figure.Gate.Wave', 'thm', 'unique'),
    ('R5SeriesFigureWaveRoot', 'R5Series.Figure.Gate.Wave', 'thm', 'next_edge'),
    ('R5SeriesFigureWaveBuild', 'R5Series.Figure.Gate.Wave', 'thm', 'next_weak'),
    ('R5SeriesFigureWaveClip', 'R5Series.Figure.Gate.Wave', 'thm', 'next_ordinary'),
    ('R5SeriesFigureWavePeak', 'R5Series.Figure.Gate.Wave', 'thm', 'bound_pair end_of_pair row_zero'),
    ('R5SeriesFigureWaveRepeat', 'R5Series.Figure.Gate.Wave.End', 'thm', 'child_eq cols_child column length_child next_mark'),
    ('R5SeriesFigureWaveRepeat', 'R5Series.Figure.Gate.Wave', 'thm', 'children floor root_zero'),
    ('R5SeriesFigureWaveRank', 'R5Series.Figure.Gate.Wave', 'thm', 'price rank step'),
    ('R5SeriesFigureWaveSpan', 'R5Series.Figure.Gate.Wave', 'thm', 'window'),
    ('R5SeriesFigureWaveSegment', 'R5Series.Figure.Gate.Wave.Real', 'thm', 'lower upper'),
    ('R5SeriesFigureWaveSegment', 'R5Series.Figure.Gate.Wave', 'thm', 'initial position row_position split'),
    ('R5SeriesFigureWaveRead', 'R5Series.Figure.Gate.Wave', 'thm', 'bounds'),
    ('R5SeriesFigureWaveParse', 'R5Series.Figure.Gate.Wave.Side', 'thm', 'combine_sound step_sound'),
    ('R5SeriesFigureWaveLoad', 'R5Series.Figure.Gate.Wave.Side', 'thm', 'lower_ok missed_next port_next'),
    ('R5SeriesFigureWaveComplete', 'R5Series.Figure.Gate.Wave.Side', 'thm', 'complete graph inner_iff top_complete'),
    ('R5SeriesFigureWaveRun', 'R5Series.Figure.Gate.Wave.Shape', 'thm', 'pair'),
    ('R5SeriesFigureWaveRun', 'R5Series.Figure.Gate.Wave', 'thm', 'added_peak added_row added_whole extends_falls graph inverse ordinary_success success_iff weak_success'),
    ('R5SeriesFigureWaveRun', 'R5Translator', 'def', 'waves'),
    ('R5SeriesFigureWaveExact', 'R5Series.Figure.Gate.Wave', 'thm', 'positive_exact row_window zero_exact'),
    ('R5SeriesFigureWaveRange', 'R5Series.Figure.Gate.Wave', 'thm', 'raised_iff whole_iff'),
    ('R5SeriesFigureWaveCore', 'R5Series.Figure.Gate.Wave', 'thm', 'strict test'),
    ('R5SeriesFigureWaveTotal', 'R5Series.Figure.Gate.Wave', 'thm', 'shape_closed total totalB'),
    ('R5SeriesFigureWaveFamily', 'R5Series.Figure.Gate.Wave', 'thm', 'family first unit_below'),
    ('R5SeriesFigureWaveCofinal', 'R5Series.Figure.Gate.Wave', 'thm', 'climb series'),
    ('R5SeriesFigureWaveDirect', 'R5Series.Figure.Gate.Wave', 'def', 'direct'),
    ('R5SeriesFigureWaveDirect', 'R5Series.Figure.Gate.Wave', 'thm', 'examples'),
    ('R5SeriesFigureCycleJump', 'R5Series.Figure.Gate.Cycle.Source', 'thm', 'step'),
    ('R5SeriesFigureCycleUpper', 'R5Series.Figure.Gate.Cycle.Loop', 'thm', 'children limit upper'),
    ('R5SeriesFigureCycleUpper', 'R5Series.Figure.Gate.Cycle.Source', 'thm', 'upper'),
    ('R5SeriesFigureCycleLater', 'R5Series.Figure.Gate.Cycle.Copy', 'thm', 'fixed_column'),
    ('R5SeriesFigureCycleAdjacent', 'R5Series.Figure.Gate.Cycle.Deck', 'thm', 'adjacent first'),
    ('R5SeriesFigureCycleChoice', 'R5Series.Figure.Gate.Cycle.Deck', 'thm', 'early_iff'),
    ('R5SeriesFigureCycleChoice', 'R5Series.Figure.Gate.Cycle', 'thm', 'upper'),
    ('R5SeriesFigureCycleRank', 'R5Series.Figure.Gate.Cycle.Jump', 'thm', 'children floor next_rank price rank step'),
    ('R5SeriesFigureCycleLimit', 'R5Series.Figure.Gate.Cycle', 'thm', 'children iterate_zero price rank'),
    ('R5SeriesFigureCycleBound', 'R5Series.Figure.Gate.Cycle', 'thm', 'crest_cols crest_word'),
    ('R5SeriesFigureCycleSpan', 'R5Series.Figure.Gate.Cycle', 'thm', 'bound window'),
    ('R5SeriesFigureCycleBands', 'R5Series.Figure.Gate.Cycle', 'thm', 'crest_bound first floor initial lower'),
    ('R5SeriesFigureCycleCount', 'R5Series.Figure.Gate.Cycle', 'thm', 'position'),
    ('R5SeriesFigureCycleSplit', 'R5Series.Figure.Gate.Cycle', 'thm', 'crest_iff crest_known crest_short crest_window point_position split'),
    ('R5SeriesFigureCycleRead', 'R5Series.Figure.Gate.Cycle', 'thm', 'bounds'),
    ('R5SeriesFigureCycleParse', 'R5Series.Figure.Gate.Cycle.Side', 'thm', 'combine_sound step_sound'),
    ('R5SeriesFigureCycleLoad', 'R5Series.Figure.Gate.Cycle.Side', 'thm', 'lower_ok missed_next port_next'),
    ('R5SeriesFigureCycleComplete', 'R5Series.Figure.Gate.Cycle.Side', 'thm', 'complete graph inner_iff top_complete'),
    ('R5SeriesFigureCycleRun', 'R5Series.Figure.Gate.Cycle.Shape', 'thm', 'pair'),
    ('R5SeriesFigureCycleRun', 'R5Series.Figure.Gate.Cycle', 'thm', 'extends_waves graph inverse ordinary_success success_iff weak_success'),
    ('R5SeriesFigureCycleRun', 'R5Translator', 'def', 'cycles'),
    ('R5SeriesFigureCycleNew', 'R5Series.Figure.Gate.Cycle.Shape', 'thm', 'limit_at'),
    ('R5SeriesFigureCycleNew', 'R5Series.Figure.Gate.Cycle', 'thm', 'added_iter added_limit'),
    ('R5SeriesFigureCycleRange', 'R5Series.Figure.Gate.Cycle', 'thm', 'raised_iff whole_iff'),
    ('R5SeriesFigureCycleExact', 'R5Series.Figure.Gate.Cycle', 'thm', 'lower_window point_window positive_exact zero_exact'),
    ('R5SeriesFigureCycleCore', 'R5Series.Figure.Gate.Cycle', 'thm', 'strict test'),
    ('R5SeriesFigureCycleTotal', 'R5Series.Figure.Gate.Cycle', 'thm', 'shape_closed total totalB'),
    ('R5SeriesFigureCycleEndpoint', 'R5Series.Figure.Gate.Cycle', 'thm', 'limit_exact ordinary_crest split_limit to_crest weak_crest'),
    ('R5SeriesFigureCycleFamily', 'R5Series.Figure.Gate.Cycle', 'thm', 'added_whole family series unit_below'),
    ('R5SeriesFigureCycleDirect', 'R5Series.Figure.Gate.Cycle', 'def', 'direct'),
    ('R5SeriesFigureCycleDirect', 'R5Series.Figure.Gate.Cycle', 'thm', 'example_tight examples tight_iff'),
    ('R5SeriesFigureArchValue', 'R5Series.Figure.Gate.Arch.Link', 'thm', 'rank'),
    ('R5SeriesFigureArchLevel', 'R5Series.Figure.Gate.Arch.Link', 'thm', 'position'),
    ('R5SeriesFigureArchLink', 'R5Series.Figure.Gate.Arch.Source', 'thm', 'initial step'),
    ('R5SeriesFigureArchLoop', 'R5Series.Figure.Gate.Arch.Loop', 'thm', 'children rank'),
    ('R5SeriesFigureArchSucc', 'R5Series.Figure.Gate.Arch', 'thm', 'next_word'),
    ('R5SeriesFigureArchBridge', 'R5Series.Figure.Gate.Arch.Peak', 'thm', 'step_code'),
    ('R5SeriesFigureArchPeakLimit', 'R5Series.Figure.Gate.Arch.High', 'thm', 'children'),
    ('R5SeriesFigureArchOrder', 'R5Series.Figure.Gate.Arch', 'thm', 'lower roof_unit unit_le'),
    ('R5SeriesFigureArchStack', 'R5Series.Figure.Gate.Arch.Holds', 'thm', 'first'),
    ('R5SeriesFigureArchStack', 'R5Series.Figure.Gate.Arch.Stack', 'thm', 'lower'),
    ('R5SeriesFigureArchEpsilon', 'R5Series.Figure.Gate.Arch', 'thm', 'normal_price unit_price'),
    ('R5SeriesFigureArchSuccessor', 'R5Series.Figure.Gate.Arch.Source', 'thm', 'price rank'),
    ('R5SeriesFigureArchSuccessor', 'R5Series.Figure.Gate.Arch', 'thm', 'step_price'),
    ('R5SeriesFigureArchPrice', 'R5Series.Figure.Gate.Arch.Loop', 'thm', 'price'),
    ('R5SeriesFigureArchPrice', 'R5Series.Figure.Gate.Arch', 'thm', 'child_price limit_price price rank'),
    ('R5SeriesFigureArchZeta', 'R5Series.Figure.Gate.Arch.High', 'thm', 'rank'),
    ('R5SeriesFigureArchZeta', 'R5Series.Figure.Gate.Arch.Peak', 'thm', 'child_rank rank'),
    ('R5SeriesFigureArchZeta', 'R5Series.Figure.Gate.Arch', 'thm', 'zeta_eq zeta_gt zeta_le'),
    ('R5SeriesFigureArchBound', 'R5Series.Figure.Gate.Arch.Holds', 'thm', 'columns'),
    ('R5SeriesFigureArchBound', 'R5Series.Figure.Gate.Arch', 'thm', 'crest_lt near_bound'),
    ('R5SeriesFigureArchSpan', 'R5Series.Figure.Gate.Arch', 'thm', 'bound window'),
    ('R5SeriesFigureArchEndpoint', 'R5Series.Figure.Gate.Arch', 'thm', 'limit_ok'),
    ('R5SeriesFigureArchWalk', 'R5Series.Figure.Gate.Arch', 'thm', 'initial_zone'),
    ('R5SeriesFigureArchPartition', 'R5Series.Figure.Gate.Arch', 'thm', 'first_reaches reaches_next split'),
    ('R5SeriesFigureArchSeat', 'R5Series.Figure.Gate.Arch.Seat', 'thm', 'bounds floor'),
    ('R5SeriesFigureArchLocated', 'R5Series.Figure.Gate.Arch.Located', 'thm', 'first limit next'),
    ('R5SeriesFigureArchUnique', 'R5Series.Figure.Gate.Arch.Located', 'thm', 'unique'),
    ('R5SeriesFigureArchUnique', 'R5Series.Figure.Gate.Arch.Seat', 'thm', 'position'),
    ('R5SeriesFigureArchUnique', 'R5Series.Figure.Gate.Arch', 'thm', 'unique'),
    ('R5SeriesFigureArchRange', 'R5Series.Figure.Gate.Arch', 'thm', 'raised_iff whole_iff'),
    ('R5SeriesFigureArchOld', 'R5Series.Figure.Gate.Arch', 'thm', 'crest_eq unit_mem unit_seat unit_walk'),
    ('R5SeriesFigureArchBatch', 'R5Series.Figure.Gate.Arch.Batch', 'thm', 'positive_eq'),
    ('R5SeriesFigureArchParse', 'R5Series.Figure.Gate.Arch.Side', 'thm', 'combine_sound step_sound'),
    ('R5SeriesFigureArchLoad', 'R5Series.Figure.Gate.Arch.Side', 'thm', 'lower_ok missed_next port_next'),
    ('R5SeriesFigureArchComplete', 'R5Series.Figure.Gate.Arch.Side', 'thm', 'complete graph inner_iff limits top_complete'),
    ('R5SeriesFigureArchRun', 'R5Series.Figure.Gate.Arch.Shape', 'thm', 'pair'),
    ('R5SeriesFigureArchRun', 'R5Series.Figure.Gate.Arch', 'thm', 'extends_cycles graph inverse ordinary_success success_iff weak_success'),
    ('R5SeriesFigureArchRun', 'R5Translator', 'def', 'arches'),
    ('R5SeriesFigureArchNew', 'R5Series.Figure.Gate.Arch', 'thm', 'added_peak added_rows added_whole crest_mem crest_seat strict_row'),
    ('R5SeriesFigureArchExact', 'R5Series.Figure.Gate.Arch.Seat', 'thm', 'whole_window window'),
    ('R5SeriesFigureArchExact', 'R5Series.Figure.Gate.Arch', 'thm', 'peak_window positive_exact seat_window zero_exact'),
    ('R5SeriesFigureArchNearEnd', 'R5Series.Figure.Gate.Arch', 'thm', 'before_next near_whole next_cols'),
    ('R5SeriesFigureArchCore', 'R5Series.Figure.Gate.Arch', 'thm', 'strict test'),
    ('R5SeriesFigureArchTotal', 'R5Series.Figure.Gate.Arch', 'thm', 'shape_closed total totalB'),
    ('R5SeriesFigureArchBump', 'R5Series.Figure.Gate.Arch.Shape', 'thm', 'limit_at'),
    ('R5SeriesFigureArchLadder', 'R5Series.Figure.Gate.Arch.Shape', 'thm', 'child'),
    ('R5SeriesFigureArchLadder', 'R5Series.Figure.Gate.Arch', 'thm', 'added_child children_eq first_high'),
    ('R5SeriesFigureArchOptimal', 'R5Series.Figure.Gate.Arch.Loop', 'thm', 'same'),
    ('R5SeriesFigureArchOptimal', 'R5Series.Figure.Gate.Arch', 'thm', 'allowed allowed_stack'),
    ('R5SeriesFigureArchMaximum', 'R5Series.Figure.Gate.Arch.AtLoop', 'thm', 'allowed'),
    ('R5SeriesFigureArchMaximum', 'R5Series.Figure.Gate.Arch.Loop', 'thm', 'proper'),
    ('R5SeriesFigureArchMaximum', 'R5Series.Figure.Gate.Arch.Seat', 'thm', 'allowed'),
    ('R5SeriesFigureArchMaximum', 'R5Series.Figure.Gate.Arch', 'thm', 'first_loop'),
    ('R5SeriesFigureArchSum', 'R5Series.Figure.Gate.Arch.Seat', 'thm', 'rank'),
    ('R5SeriesFigureArchFamily', 'R5Series.Figure.Gate.Arch.Seat', 'thm', 'family series'),
    ('R5SeriesFigureArchDirect', 'R5Series.Figure.Gate.Arch', 'def', 'direct'),
    ('R5SeriesFigureArchDirect', 'R5Series.Figure.Gate.Arch', 'thm', 'example_near examples series'),
    ('R5ExpAdd', 'R5Global.Exponents', 'thm', 'split'),
    ('R5ExpPair', 'R5Global.Exponents', 'thm', 'only stamp_rank stamp_window'),
    ('R5ExpRead', 'R5Global.Exponents', 'thm', 'splitB splitY'),
    ('R5ExpRun', 'R5Global.Exponents', 'thm', 'complete graph inherit_range next pair power_graph rank'),
    ('R5ExpReduce', 'R5Global.Exponents', 'thm', 'complete_atom necessary total_iff'),
    ('R5ExpBack', 'R5Global.Exponents', 'thm', 'band_iff rest_iff solves_iff stamp_iff total totalB total_back'),
    ('R5ExpFamily', 'R5Global.Exponents', 'thm', 'base_family family new_pairs proper strict strictB'),
    ('R5ExpTwins', 'R5Global.Exponents.Twins', 'thm', 'rank'),
    ('R5ExpGate', 'R5Global.Exponents.Twins', 'thm', 'lower_four'),
    ('R5ExpChange', 'R5Global.Exponents.Twins', 'thm', 'next_peak'),
    ('R5ExpTier', 'R5Global.Exponents.Tier', 'thm', 'lower'),
    ('R5ExpTierRun', 'R5Global.Exponents.Tier', 'thm', 'complete graph inherit_range next pair power_graph rank'),
    ('R5ExpTierReduce', 'R5Global.Exponents.Tier', 'thm', 'complete_atom necessary total_iff'),
    ('R5ExpTierBack', 'R5Global.Exponents.Tier', 'thm', 'local_iff lower_iff rest_iff solves_iff total totalB total_back'),
    ('R5ExpTierFamily', 'R5Global.Exponents.Tier', 'thm', 'family new_pairs proper strict strictB'),
    ('R5LayersFive', 'R5Global.Layers', 'thm', 'lower_five'),
    ('R5LayersRange', 'R5Global.Layers.Gate', 'thm', 'rank'),
    ('R5LayersRange', 'R5Global.Layers', 'thm', 'bound'),
    ('R5LayersTransfer', 'R5Global.Layers', 'thm', 'transfer'),
    ('R5LayersEquiv', 'R5Global.Layers', 'thm', 'low_bound lower'),
    ('R5LayersJoin', 'R5Global.Layers.Jump', 'thm', 'split'),
    ('R5LayersStep', 'R5Global.Layers', 'thm', 'same'),
    ('R5LayersRun', 'R5Global.Layers', 'thm', 'complete graph inherit_range next pair power_graph rank'),
    ('R5LayersReduce', 'R5Global.Layers', 'thm', 'added complete_atom necessary total_iff'),
    ('R5LayersBack', 'R5Global.Layers', 'thm', 'band_iff rest_iff solves_iff total totalB total_back'),
    ('R5LayersInterval', 'R5Global.Layers', 'thm', 'covered covered_add'),
    ('R5LayersStrict', 'R5Global.Layers', 'thm', 'family new_pairs proper strict strictB'),
    ('R5Layers', 'R5Global.Layers', 'thm', 'combined combinedB full_iff inherited'),
    ('R5HigherReader', 'R5Global.Layers.Higher', 'thm', 'graphB graphY successful'),
    ('R5HigherDown', 'R5Global.Layers.Higher', 'thm', 'check_iff downB_iff downY_iff extract first'),
    ('R5HigherAction', 'R5Global.Layers.Higher', 'thm', 'read_iff'),
    ('R5HigherRun', 'R5Global.Layers.Higher', 'thm', 'complete graph inherit_range next pair power_graph rank'),
    ('R5HigherEdge', 'R5Global.Layers.Higher', 'thm', 'edge_iff'),
    ('R5HigherReduce', 'R5Global.Layers.Higher', 'thm', 'complete_atom necessary total_iff'),
    ('R5HigherBack', 'R5Global.Layers.Higher', 'thm', 'left_test right_test testB testY total totalB'),
    ('R5HigherRows', 'R5Global.Layers.Higher', 'thm', 'bound floor'),
    ('R5HigherGap', 'R5Global.Layers.Higher', 'thm', 'exact_missing'),
    ('R5HigherStrict', 'R5Global.Layers.Higher', 'thm', 'added formula inherited new_pairs strict strictB strictY whole'),
    ('R5HigherFill', 'R5Global.Layers.Higher', 'thm', 'lower_add'),
    ('R5HigherFull', 'R5Global.Layers.Higher', 'thm', 'all_iff closed covered full_iff'),
    ('R5HigherInterval', 'R5Global.Layers.Higher', 'thm', 'towers'),
    ('R5Higher', 'R5Global.Layers.Higher.SolvedAt', 'thm', 'pair'),
    ('R5Higher', 'R5Global.Layers.Higher', 'thm', 'family next_roof'),
    ('R5BeyondInner', 'R5Global.Layers.Beyond', 'thm', 'extract first'),
    ('R5BeyondTimes', 'R5Global.Layers.Beyond', 'thm', 'limit_core times_rank'),
    ('R5BeyondSum', 'R5Global.Layers.Beyond', 'thm', 'plusB_iff plusY_iff'),
    ('R5BeyondStep', 'R5Global.Layers.Beyond', 'thm', 'valid_iff'),
    ('R5BeyondRun', 'R5Global.Layers.Beyond', 'thm', 'complete graph inherit_range next pair power_graph rank'),
    ('R5BeyondCore', 'R5Global.Layers.Beyond', 'thm', 'core_b core_y'),
    ('R5BeyondRemove', 'R5Global.Layers.Beyond', 'thm', 'local_step'),
    ('R5BeyondTotal', 'R5Global.Layers.Beyond', 'thm', 'complete_atom necessary total totalB total_iff'),
    ('R5BeyondFull', 'R5Global.Layers.Beyond', 'thm', 'full_iff initial interval_iff product'),
    ('R5BeyondPoints', 'R5Global.Layers.Beyond', 'thm', 'graphB graphY'),
    ('R5BeyondInterval', 'R5Global.Layers.Beyond', 'thm', 'initial_eight initial_nine'),
    ('R5BeyondStrict', 'R5Global.Layers.Beyond', 'thm', 'large_core new_pairs root_core strict strictB strictY'),
    ('R5BeyondRemaining', 'R5Global.Layers.Beyond', 'thm', 'combined combinedB edge_iff extra_iff inner_iff remain_iff'),
    ('R5Beyond', 'R5Global.Layers.Beyond', 'thm', 'high_iff low_step root_iff tail_step'),
    ('R5BeyondFrontier', 'R5Global.Layers.Beyond', 'thm', 'first_missing next_core strict_limit'),
    ('R5PowersOrd', 'R5Global.Layers.Powers', 'thm', 'child_code port_rank'),
    ('R5PowersDoor', 'R5Global.Layers.Powers.Door', 'thm', 'equal local_rank rank'),
    ('R5PowersColumns', 'R5Global.Layers.Powers', 'thm', 'band_column first_column first_height peak_column'),
    ('R5PowersWeak', 'R5Global.Layers.Powers', 'thm', 'unit_space'),
    ('R5PowersRead', 'R5Global.Layers.Powers', 'thm', 'readB_iff readY_iff'),
    ('R5PowersRun', 'R5Global.Layers.Powers', 'thm', 'complete graph next pair'),
    ('R5PowersCover', 'R5Global.Layers.Powers.AtKey', 'thm', 'bounds cover product step'),
    ('R5PowersFull', 'R5Global.Layers.Powers.AtKey', 'thm', 'full_iff'),
    ('R5PowersFull', 'R5Global.Layers.Powers', 'thm', 'full_iff high_iff initial split'),
    ('R5PowersGlobal', 'R5Global.Layers.Powers.Global', 'thm', 'complete graph next pair power_graph rank'),
    ('R5PowersGap', 'R5Global.Layers.Powers.Global', 'thm', 'excluded'),
    ('R5PowersGap', 'R5Global.Layers.Powers', 'thm', 'span_iff span_rank'),
    ('R5PowersResolve', 'R5Global.Layers.Powers.Global', 'thm', 'local_step'),
    ('R5PowersTotal', 'R5Global.Layers.Powers.Global', 'thm', 'complete_atom necessary total totalB total_iff'),
    ('R5PowersEmbed', 'R5Global.Layers.Powers.Global', 'thm', 'inherit_range'),
    ('R5PowersEmbed', 'R5Global.Layers.Powers.Global', 'def', 'sums'),
    ('R5PowersRemain', 'R5Global.Layers.Powers.Global', 'thm', 'combined combinedB remain_iff'),
    ('R5PowersFrontier', 'R5Global.Layers.Powers.Global', 'thm', 'edge_bound first_missing proper repaired strictB strictY'),
    ('R5PowersWindow', 'R5Global.Layers.Powers.Global', 'thm', 'initial local_cover next_eps product step_key success'),
    ('R5Powers', 'R5Global.Layers.Powers.Global', 'thm', 'high_iff low_step tail_step'),
    ('R5EpsWeak', 'R5Global.Layers.Eps', 'thm', 'rich_same'),
    ('R5EpsLoop', 'R5Global.Layers.Eps', 'thm', 'high_iff'),
    ('R5EpsGap', 'R5Global.Layers.Eps', 'thm', 'split two_bounds'),
    ('R5EpsRise', 'R5Global.Layers.Eps', 'thm', 'valid_iff'),
    ('R5EpsRead', 'R5Global.Layers.Eps', 'thm', 'bound readB_iff readY_iff'),
    ('R5EpsRun', 'R5Global.Layers.Eps.Global', 'thm', 'complete graph next pair power_graph rank'),
    ('R5EpsRun', 'R5Global.Layers.Eps.Global', 'def', 'sums'),
    ('R5EpsLimit', 'R5Global.Layers.Eps', 'thm', 'last_iff limit_iff'),
    ('R5EpsResolve', 'R5Global.Layers.Eps.Global', 'thm', 'local_step local_step_below'),
    ('R5EpsTotal', 'R5Global.Layers.Eps.Global', 'thm', 'complete_atom necessary total totalB total_iff'),
    ('R5EpsEmbed', 'R5Global.Layers.Eps.Global', 'thm', 'inherit_range'),
    ('R5EpsRemain', 'R5Global.Layers.Eps.Global', 'thm', 'combined combinedB positive remain_iff window'),
    ('R5EpsCover', 'R5Global.Layers.Eps.Global', 'thm', 'covered_old full_iff product success successor'),
    ('R5EpsOmega', 'R5Global.Layers.Eps.At', 'thm', 'upper'),
    ('R5EpsOmega', 'R5Global.Layers.Eps', 'thm', 'limit strict tower_b tower_y'),
    ('R5EpsBounds', 'R5Global.Layers.Eps.Global', 'thm', 'finite_tower initial'),
    ('R5EpsBounds', 'R5Global.Layers.Eps', 'thm', 'eight_bound initial_bound limits nine_bound'),
    ('R5EpsFrontier', 'R5Global.Layers.Eps.Global', 'thm', 'first_missing proper repaired strictB strictY to_limit'),
    ('R5Eps', 'R5Global.Layers.Eps.Global', 'thm', 'climb first_chain high_iff high_tower initial_lt not_total tail_step tower_success transfer'),
    ('R5ELimitRank', 'R5Global.Layers.ELimit.Cap', 'thm', 'rank'),
    ('R5ELimitRank', 'R5Global.Layers.ELimit', 'thm', 'children'),
    ('R5ELimitWeak', 'R5Global.Layers.ELimit', 'thm', 'adjacent'),
    ('R5ELimitOrd', 'R5Global.Layers.ELimit', 'thm', 'first'),
    ('R5ELimitCross', 'R5Global.Layers.ELimit', 'thm', 'unit_case'),
    ('R5ELimitStack', 'R5Global.Layers.ELimit', 'thm', 'nextCap position'),
    ('R5ELimitPath', 'R5Global.Layers.ELimit', 'thm', 'unitB'),
    ('R5ELimitAll', 'R5Global.Layers.ELimit', 'thm', 'below_iff'),
    ('R5ELimitRead', 'R5Global.Layers.ELimit', 'thm', 'recover'),
    ('R5ELimitRun', 'R5Global.Layers.ELimit.Global', 'thm', 'complete graph next pair power_graph rank'),
    ('R5ELimitRun', 'R5Global.Layers.ELimit.Global', 'def', 'sums'),
    ('R5ELimitCover', 'R5Global.Layers.ELimit.Global', 'thm', 'covered_old full_iff inherit_range product success successor'),
    ('R5ELimitDouble', 'R5Global.Layers.ELimit.Global', 'thm', 'cover double_iff'),
    ('R5ELimitDouble', 'R5Global.Layers.ELimit', 'thm', 'floor'),
    ('R5ELimitIter', 'R5Global.Layers.ELimit.Global', 'thm', 'climb firstChain initial proper repaired'),
    ('R5ELimitIter', 'R5Global.Layers.ELimit', 'thm', 'lower'),
    ('R5ELimitMark', 'R5Global.Layers.ELimit', 'thm', 'mark_iff'),
    ('R5ELimitResolve', 'R5Global.Layers.ELimit.Global', 'thm', 'local_step local_step_below'),
    ('R5ELimitTotal', 'R5Global.Layers.ELimit.Global', 'thm', 'complete_atom necessary total totalB total_iff'),
    ('R5ELimitRemain', 'R5Global.Layers.ELimit.Global', 'thm', 'combined combinedB remain_iff window'),
    ('R5ELimitEdge', 'R5Global.Layers.ELimit.Global', 'thm', 'eight_bound first_missing limits nine_bound strictB strictY'),
    ('R5ELimit', 'R5Global.Layers.ELimit.Global', 'thm', 'high_iff higher_iff not_total repairedAt tail_step transfer'),
    ('R5TranslatorDouble', 'R5Translator.Common', 'thm', 'fourth fromDomain fromPeaks front_eq inRows notLow tiny'),
    ('R5TranslatorFamilies', 'R5Translator.Common', 'thm', 'added_prefix append_prefix before initial insert_prefix intersection onFull prior_extended prior_stems'),
    ('R5TranslatorWide', 'R5Translator', 'thm', 'exact_new keeps missing new_doubles new_iff new_terminals on_double success wide_graph wide_inverse'),
    ('R5TranslatorWide', 'R5Translator', 'def', 'wide'),
    ('R5TranslatorClosure', 'R5Translator.Closure', 'thm', 'fromWide head_large head_small includes limit mono mono_range mono_term old seed'),
    ('R5TranslatorNarrow', 'R5Translator.Narrow', 'thm', 'double_iff from_old in_class left lower old_iff to_old'),
    ('R5TranslatorReduce', 'R5Translator.Reduce', 'thm', 'excluded first ordinary remove remove_back same second smaller weak'),
    ('R5TranslatorAlgebra', 'R5Translator.Translation', 'thm', 'assoc'),
    ('R5TranslatorAlgebra', 'R5Translator', 'def', 'algebra'),
    ('R5TranslatorAlgebra', 'R5Translator', 'thm', 'algebra_graph algebra_inverse algebra_translated all_doubles all_stems correct inherited optimal previous total total_back wider'),
    ('R5TranslatorIncrease', 'R5Translator', 'thm', 'double_extra other power_extra skip'),
    ('R5TranslatorReach', 'R5Translator.Integration', 'thm', 'algebraic before expand local_base previous ranges terms to_range to_term'),
    ('R5TranslatorUnified', 'R5Translator.Integration', 'thm', 'algebra_ok arches_ok cycles_ok epsilon initial limits retains same strict total totalB'),
    ('R5TranslatorUnified', 'R5Translator', 'def', 'unified'),
    ('R5TranslatorUnified', 'R5Translator', 'thm', 'unified_graph unified_inverse unified_translated'),
    ('R5TranslatorFrontier', 'R5Translator.Integration', 'thm', 'above dual excluded frontier no_arch not_total positive program_prefix restricted small_header small_peaks small_single small_window'),
    ('R5TranslatorSeeds', 'R5Translator.Integration', 'thm', 'first_arch first_fall first_left first_low first_missing first_pair first_small no_lift no_local seeds'),
]
ONLY_PROPEXT = {'R5Series.Figure.Nest.Floor.many_zero', 'R5Series.Figure.All.split', 'R5Series.Figure.All.encode', 'R5Global.split_one', 'R5Global.Ordinary.first_blank', 'R5Series.Figure.Gate.Zero.split_two', 'R5Series.Figure.Gate.Zero.plus_unit', 'R5Series.Figure.Gate.Wave.row_zero', 'R5Series.Figure.Gate.Cycle.crest_word', 'R5Series.Figure.Gate.Cycle.first', 'R5Global.Layers.Eps.split', 'R5Global.Layers.Eps.tower_y', 'R5Global.Layers.ELimit.recover', 'R5Translator.skip', 'R5Translator.Integration.small_header'} | {'R5Series.Figure.Nest.plug'} | {'R5HighIntegrate.' + n for n in ('toOrdinary', 'index', 'toWeak', 'index_L')}
ROOTS = [(m, ns + '.' + n, kind) for m, ns, kind, names in GROUPS for n in names.split()]
NO_AXIOMS = {'R5Series.Figure.Gate.Fall.lower', 'R5Series.Figure.Gate.Cycle.iterate_zero'} | {'R5Series.Figure.budget', 'R5Series.Nine.fromY', 'R5Series.Nine.ordinary'}
NO_CHOICE = {'R5Series.Figure.All.decode', 'R5Series.Figure.All.same', 'R5Series.Figure.All.gap_transfer', 'R5Series.Figure.All.checks', 'R5Series.Figure.Gate.under_first', 'R5Series.Figure.Gate.full_iff', 'R5Series.Figure.Gate.gap_iff', 'R5Series.Figure.Gate.small_iff', 'R5Series.Figure.Gate.Zero.clear_iff', 'R5Series.Figure.Gate.Wave.direct', 'R5Series.Figure.Gate.Cycle.crest_cols', 'R5Series.Figure.Gate.Cycle.direct', 'R5Series.Figure.Gate.Arch.roof_unit', 'R5Series.Figure.Gate.Arch.direct', 'R5Global.Layers.Eps.tower_b', 'R5Translator.Integration.first_low'} | {'R5Series.Figure.Nest.Reader.parse', 'R5Series.Figure.Nest.Reader.run', 'R5Translator.Outside.nine', 'R5Series.Figure.Digit.decode', 'R5Series.Rows.labels_inc'} | {'R5TriProbe.' + n for n in ('follow_cons', 'length', 'code_L')} | {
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
    if (len(files) != 1602 or sum(n.startswith('R5Translator') for n in files) != 21 or 'R5Translator' not in files or sum(n.startswith('R5Series') for n in files) != 362 or sum(n.startswith('R5High') and not n.startswith('R5Higher') for n in files) != 247 or sum(n.startswith('R5Point') for n in files) != 30 or sum(n.startswith('R5Tri') for n in files) != 82 or
            sum(n.startswith('OrdinalBridge.') for n in files) != 7 or
            sum(n.startswith(('R5Global', 'R5Exp', 'R5Layers', 'R5Higher', 'R5Beyond', 'R5Powers', 'R5Eps', 'R5ELimit')) for n in files) != 161):
        raise SystemExit('Expected 699 original modules (seven OrdinalBridge) and 82 R5Tri modules plus 247 high-level comparison modules, 30 point modules plus 362 series modules and 21 translator modules plus 161 arithmetic and layer modules')
    if len({n for _, n, _ in ROOTS}) != 1674 or any(m not in files for m, _, _ in ROOTS):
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
