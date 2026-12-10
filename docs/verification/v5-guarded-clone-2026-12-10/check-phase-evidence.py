#!/usr/bin/env python3
"""Check the exact proof inventory, old-file preservation and phase evidence.

Run the Lean build and both axiom drivers first. This script checks their
recorded evidence; it does not replace Lean elaboration or its kernel.
"""
from pathlib import Path
import collections
import hashlib
import importlib.util
import json
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p / 'lakefile.toml').is_file())
BASE = '3a3270b88ae1b06a3ef6560840210a0d2f087003'
DRAFT = 'aca06f5360e4bfa6a37428fdf5a1f4efd1ac2c73'
spec = importlib.util.spec_from_file_location('phase_audit', HERE / 'prepare-v5-guarded-clone-audit.py')
audit = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = audit
spec.loader.exec_module(audit)

def git(*args):
    return subprocess.check_output(['git', *args], cwd=REPO)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def paths_at(commit, prefix):
    return [p for p in git('ls-tree', '-r', '--name-only', commit, prefix).decode().splitlines()
            if p.endswith('.lean')]

def declaration_inventory(commit):
    entries = []
    paths = paths_at(commit, 'TuranUniversality/StructuralThree')
    for path in paths:
        found, _ = audit.scan_source(git('show', f'{commit}:{path}').decode(), path)
        entries.extend(found)
    return paths, entries

def closure(module):
    visited = set()
    def visit(name):
        if name in visited:
            return
        path = REPO / (name.replace('.', '/') + '.lean')
        if not path.is_file():
            return
        visited.add(name)
        for imported in re.findall(r'(?m)^(?:public )?import (\S+)', path.read_text()):
            visit(imported)
    visit(module)
    return visited

current = audit.scan_tree(REPO)
expected = json.loads((HERE / 'v5-guarded-clone-audit-expected.json').read_text())
for key in ('entries', 'module_entries', 'declarations', 'theorems'):
    assert current[key] == expected[key], f'Source inventory changed: {key}'
three_log = (HERE / 'v5-guarded-clone-axioms.log').read_bytes()
three_check = audit.verify_records(current['entries'], audit.parse_log(three_log.decode()))
susp_expected = json.loads((REPO / 'docs/verification/structural-suspension-2026-12-09/v5-suspension-audit-expected.json').read_text())
susp_log = (HERE / 'v5-suspension-axioms.log').read_bytes()
susp_check = audit.verify_records(susp_expected['entries'], audit.parse_log(susp_log.decode()))

old_three, base_entries = declaration_inventory(BASE)
draft_paths, draft_entries = declaration_inventory(DRAFT)
old_susp = paths_at(BASE, 'TuranUniversality/StructuralSuspension')
protected = ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'Challenge.lean',
             'Solution.lean', 'comparator.json', 'scripts/verify-comparator.sh']
preservation = []
for path in old_three + old_susp + protected:
    before = git('show', f'{BASE}:{path}')
    now = (REPO / path).read_bytes()
    preservation.append({'file': path, 'baseline_sha256': sha(before),
                         'current_sha256': sha(now), 'unchanged': before == now})
changed = [e['file'] for e in preservation if not e['unchanged']]
assert changed == ['TuranUniversality/StructuralThree/ProtectedRandomReduction.lean'], changed
modules = {m['module'] for m in current['module_entries']}
assert modules <= closure('TuranUniversality.StructuralThree')
assert len(old_three) == 110 and len(old_susp) == 53

draft_names = {e['name'] for e in draft_entries}
base_names = {e['name'] for e in base_entries}
current_names = {e['name'] for e in current['entries']}
assert draft_names <= current_names and base_names <= current_names
new_entries = [e for e in current['entries'] if e['name'] not in draft_names]
baseline_new = [e for e in current['entries'] if e['name'] not in base_names]
new_modules = [m for m in current['module_entries'] if m['file'] not in draft_paths]
build_bytes = (HERE / 'v5-guarded-clone-build.log').read_bytes()
build = build_bytes.decode()
jobs = re.findall(r'Build completed successfully \((\d+) jobs\)', build)
assert len(jobs) == 1 and not re.search(r'(?m)^error:', build)
warnings = [line for line in build.splitlines() if line.startswith('warning:')]
new_paths = {m['file'] for m in current['module_entries'] if m['file'] not in old_three}
new_warnings = [line for line in warnings if any(p + ':' in line for p in new_paths)]
assert not new_warnings, new_warnings
policy = (HERE / 'v5-guarded-clone-source-policy.log').read_text()
assert 'no proof holes outside the 3 declared Challenge placeholders' in policy
source = (REPO / 'source/turan_universality_V5.tex').read_bytes()
assert sha(source) == '9a6245512416551ffdd1897fce782cb6bf7d52aaab1ba83e26d21bf79f41e291'

result = {
    'status': 'passed', 'date': '2026-12-10', 'timezone': 'Asia/Shanghai',
    'latest_previous_verified_commit': BASE, 'recovered_draft_commit': DRAFT,
    'aggregate_build': {'exit_code': 0, 'jobs': int(jobs[0]), 'sha256': sha(build_bytes),
                        'warning_lines': len(warnings), 'new_module_warnings': 0},
    'three': {'modules': current['modules'], 'theorems': current['theorems'],
              'declarations': current['declarations'], **three_check, 'log_sha256': sha(three_log)},
    'suspension': {'modules': susp_expected['modules'], 'theorems': susp_expected['theorems'],
                   'declarations': susp_expected['declarations'], **susp_check, 'log_sha256': sha(susp_log)},
    'this_turn': {'new_modules': len(new_modules), 'new_public_declarations': len(new_entries),
                  'new_theorems': sum(e['kind'] in ('theorem', 'lemma') for e in new_entries),
                  'new_module_entries': new_modules, 'new_declarations': new_entries},
    'since_verified_baseline': {'new_modules': current['modules'] - len(old_three),
                               'new_public_declarations': len(baseline_new),
                               'new_theorems': sum(e['kind'] in ('theorem', 'lemma') for e in baseline_new),
                               'previously_uncompiled_modules_now_verified': len(draft_paths) - len(old_three)},
    'preservation': {'unchanged_old_three_modules': len(old_three) - 1,
                     'explicit_modified_old_module': changed[0],
                     'modification': 'Added proved positive-support containment to the constructed certificate; no new input premise.',
                     'unchanged_suspension_modules': len(old_susp), 'unchanged_protected_files': len(protected),
                     'all_previous_declarations_present': True, 'public_umbrella_covers_all_three_modules': True,
                     'file_hashes': preservation},
    'source_policy': policy.strip(), 'manuscript_sha256': sha(source),
    'scope': {'theorem_1_3_complete': False, 'theorem_1_4_excluded': True,
              'concrete_rooted_typed_grammar_compiled': False,
              'actual_finite_endpoint_reduction_all_masses': True,
              'terminal_bound_identified_with_manuscript_F': False,
              'independent_kernel_replay_performed': False,
              'palomar_comparator_rerun': False,
              'remote_push_performed': False}
}
(HERE / 'v5-guarded-clone-verification.json').write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items()
                  if k in ('status', 'aggregate_build', 'three', 'suspension', 'since_verified_baseline')}, indent=2))
print(json.dumps({'this_turn': {k: v for k, v in result['this_turn'].items()
                                if k not in ('new_module_entries', 'new_declarations')}}, indent=2))
