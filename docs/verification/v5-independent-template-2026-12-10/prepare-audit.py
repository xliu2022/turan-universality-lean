#!/usr/bin/env python3
"""Frozen additive checkpoint audit. Run generate, build, print axioms, check.

The inventory covers all explicitly named public declarations in the new
dependency closure. Every tracked file of the parent commit, except the
additive StructuralThree import aggregate, must remain byte-identical.
This checks actual class sampling and whole-inner template readout, not the full V5 target.
"""
from pathlib import Path
import sys, re, json, hashlib, subprocess, importlib.util

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = '4af26d2899bea04454a6e86db1f8329bff453d99'
AGGREGATE = 'TuranUniversality/StructuralThree.lean'
SEEDS = ['TuranUniversality.StructuralThree.' + s for s in (
    'ClockedSamplingGoodProbability', 'FiniteIndependentMarginals',
    'ClassSamplingCoverage', 'FiniteSubsetTruncation', 'ClockedResultUniformTemplate',
    'ClockedRoleTemplateCompactness', 'FiniteArrayApproximation', 'CylinderFiniteArray')]
PARSER = HERE.parent/'v5-causal-cylinder-2026-12-10/prepare-audit.py'
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location('nonhalting_audit_scanner', PARSER)
scanner = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = scanner
spec.loader.exec_module(scanner)

def sha(data): return hashlib.sha256(data).hexdigest()
def git(*args, data=None):
    return subprocess.check_output(['git', *args], cwd=ROOT, input=data)
def require(p, msg):
    if not p: raise RuntimeError(msg)

def old_files():
    paths = git('ls-tree','-r','--name-only','-z',BASE).decode().rstrip('\0').split('\0')
    data = git('cat-file','--batch',data=''.join(f'{BASE}:{p}\n' for p in paths).encode())
    result={}; pos=0
    for p in paths:
        end=data.index(b'\n',pos); header=data[pos:end].split(); size=int(header[-1]); pos=end+1
        require(header[1]==b'blob',f'not a blob: {p}')
        result[p]=data[pos:pos+size]; pos+=size+1
    require(pos==len(data),'trailing git batch output')
    return result

def generate():
    old=old_files(); preserved=[]
    for p,b in old.items():
        if p==AGGREGATE: continue
        require((ROOT/p).read_bytes()==b,f'old file changed: {p}')
        preserved.append({'path':p,'sha256':sha(b)})
    seen=set(); pending=list(SEEDS)
    while pending:
        m=pending.pop()
        if m in seen: continue
        p=m.replace('.','/')+'.lean'
        if not (ROOT/p).is_file(): continue
        seen.add(m)
        text=(ROOT/p).read_text()
        pending += re.findall(r'(?m)^(?:public )?import (TuranUniversality\.[\w.]+)\s*$',text)
    new=sorted(m for m in seen if m.replace('.','/')+'.lean' not in old)
    entries=[]; modules=[]
    for m in new:
        p=m.replace('.','/')+'.lean'; data=(ROOT/p).read_bytes()
        declarations,_=scanner.scan_source(data.decode(),p)
        entries+=declarations
        modules.append({'module':m,'path':p,'sha256':sha(data)})
    require(len({e['name'] for e in entries})==len(entries),'duplicate declarations')
    aggregate=(ROOT/AGGREGATE).read_text()
    for m in SEEDS:
        line='public import '+m
        if line not in aggregate: aggregate+='\n'+line+'\n'
    (ROOT/AGGREGATE).write_text(aggregate)
    snap={'baseline':BASE,'target':'TuranUniversality.Registry.structuralV5Statement',
          'full_strengthened_theorem_1_3_proved':False,'nonhalting_branch_all_ranks_proved':True,
          'seeds':SEEDS,'modules':modules,'entries':entries,'preserved_old_files':preserved,
          'aggregate_sha256':sha(aggregate.encode()),'allowed_axioms':sorted(scanner.audit.ALLOWED_AXIOMS)}
    (HERE/'snapshot.json').write_text(json.dumps(snap,ensure_ascii=False,indent=2)+'\n')
    (HERE/'axioms.lean').write_text('module\n\n'+'\n'.join('public import '+m for m in SEEDS)+'\n\n'+
        '\n'.join('#print axioms '+e['name'] for e in entries)+'\n')
    (HERE/'build-targets.txt').write_text('\n'.join(['TuranUniversality','Solution','TuranUniversality.StructuralThree']+SEEDS)+'\n')
    print(json.dumps({'new_modules':len(modules),'declarations':len(entries),
        'theorems':sum(e['kind'] in ('theorem','lemma') for e in entries),
        'preserved_files':len(preserved)}))

def check():
    s=json.loads((HERE/'snapshot.json').read_text())
    for rec in s['modules']+s['preserved_old_files']:
        require(sha((ROOT/rec['path']).read_bytes())==rec['sha256'],f"changed: {rec['path']}")
    require(sha((ROOT/AGGREGATE).read_bytes())==s['aggregate_sha256'],'aggregate changed')
    result=scanner.audit.verify_records(s['entries'],scanner.audit.parse_log((HERE/'axioms.log').read_text()))
    (HERE/'axiom-audit-result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))

if __name__=='__main__':
    if sys.argv[1:] == ['generate']: generate()
    elif sys.argv[1:] == ['check']: check()
    else: raise SystemExit('usage: prepare-audit.py generate|check')
