"""Cold local build and kernel replay, one named module at a time, from a new directory."""
from pathlib import Path
import hashlib, json, os, re, resource, shutil, subprocess, sys, time
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent
MODULES = "LadderBase LadderPath LadderLower LadderForest LadderUpper LadderParent Ladder LadderGrid Contract Audit".split()
SOURCE = [m+".lean" for m in MODULES] + ["lean-toolchain","lakefile.toml",
          "lake-manifest.json","replay.py","expected.log"]
BASE = {"propext","Classical.choice","Quot.sound"}

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def parse_axioms(raw, expected):
    found = {}
    for m in re.finditer(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",raw,re.M):
        name = m[1]
        if name in found: raise ValueError("duplicate "+name)
        dependencies = {s.strip() for s in (m[2] or '').split(',') if s.strip()}
        if dependencies-BASE: raise ValueError((name,dependencies-BASE))
        found[name] = sorted(dependencies)
    if set(expected) != set(found): raise ValueError(("declarations",set(expected)^set(found)))
    return found

def audit_parser_test():
    a="'X' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"
    b="'Y' does not depend on any axioms\n"
    ok=parse_axioms(a+b,['X','Y'])
    if len(ok['X'])!=3 or ok['Y']: raise ValueError("positive control")
    for s in [a.replace('Quot.sound','sorryAx')+b, a.replace(']','')+b, a, a+b+b]:
        try:parse_axioms(s,['X','Y'])
        except ValueError:continue
        raise ValueError('missed bad axiom sample')

def main():
    os.umask(0o077)
    audit_parser_test()
    if len(sys.argv)!=2 or not re.fullmatch(r'[a-zA-Z][A-Za-z0-9_-]*',sys.argv[1]):
        raise SystemExit("usage: python3 -IB replay.py NEW_SUBDIRECTORY")
    out=ROOT/sys.argv[1]
    out.mkdir(exist_ok=False)
    stats=out/'commands.jsonl'
    pkgs=Path(os.environ.get('LADDER_PACKAGES',str(ROOT/'.lake/packages'))).resolve()
    tc=Path(os.environ.get('LADDER_LEAN_ROOT',str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.33.1'))).resolve()
    hashes={f:digest(ROOT/f) for f in SOURCE}
    for f in SOURCE:shutil.copyfile(ROOT/f,out/f)
    (out/'input.sha256').write_text(''.join(f"{v}  {f}\n" for f,v in hashes.items()))
    deps=json.loads((out/'lake-manifest.json').read_bytes())['packages']
    paths=[str(out)]
    deps_log=[]
    for d in deps:
        pkg=pkgs/d['name']
        rev=subprocess.check_output(['git','--no-optional-locks','-C',str(pkg),'rev-parse','HEAD'],text=True).strip()
        if rev!=d['rev']:raise ValueError((pkg,rev,d['rev']))
        changed=subprocess.check_output(['git','--no-optional-locks','-C',str(pkg),'diff','--no-ext-diff','--name-only','HEAD','--','*.lean','lean-toolchain','lakefile.toml'],text=True)
        if changed: raise ValueError((pkg,'modified dependency sources',changed[:300]))
        paths.append(str(pkg/'.lake/build/lib/lean'))
        deps_log.append((d['name'],rev))
    (out/'versions.json').write_text(json.dumps(deps_log,indent=2)+'\n')
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(paths),
             PATH=str(tc/'bin')+os.pathsep+os.environ['PATH'],TMPDIR=str(out),OMP_NUM_THREADS='1')
    for k in ['LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS','LEAN_ABORT_ON_PANIC']:
        env.pop(k,None)
    def run(name,args):
        before=resource.getrusage(resource.RUSAGE_CHILDREN)
        start=time.monotonic()
        utc=datetime.now(timezone.utc).isoformat()
        p=subprocess.run(args,cwd=out,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        t=time.monotonic()-start
        after=resource.getrusage(resource.RUSAGE_CHILDREN)
        (out/(name+'.log')).write_text(p.stdout)
        row=dict(utc=utc,argv=args,exit=p.returncode,elapsed=round(t,4),
                 user=round(after.ru_utime-before.ru_utime,4),sys=round(after.ru_stime-before.ru_stime,4))
        with stats.open('a') as f:print(json.dumps(row),file=f)
        print(name,p.returncode,round(t,3),flush=True)
        if p.returncode or re.search(r'(?m)(?:^|: )(?:warning|error)(?:\(|:)',p.stdout):
            raise ValueError((name,p.stdout[:750]))
        return p.stdout
    version=run('version',['lean','--version'])
    if 'version 4.33.1,' not in version: raise ValueError(version)
    if list(out.glob("*.olean")):raise ValueError("build not clean")
    names=[]
    for m in MODULES:
        raw=(out/(m+'.lean')).read_text()
        if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|set_option)\b',raw):
            raise ValueError("forbidden keyword: "+m)
        names+=['Ladder.'+w for w in re.findall(r'^(?:@\[simp\] )?(?:noncomputable )?(?:theorem|abbrev|structure|def) ([\w.]+)',raw,re.M)]
        built=run('build-'+m,['lean','-j1','-o',m+'.olean',m+'.lean'])
    if len(names)!=len(set(names)) or not {"Ladder.ladder_equality","Ladder.grid_equality","Ladder.ladder_parent_equality"}.issubset(names):
        raise ValueError('invalid source index')
    audit=built
    (out/'axioms.log').write_text(audit)
    if len(names)!=92: raise ValueError('declaration count')
    baseline=ROOT/'expected.log'
    if audit.encode()!=baseline.read_bytes():raise ValueError('unexpected full type or axiom output')
    checks=parse_axioms(audit,names)
    (out/'axioms.json').write_text(json.dumps(checks,indent=2,sort_keys=True)+'\n')
    for m in MODULES:
        result=run('replay-'+m,['leanchecker','-v',m])
        if ('replaying '+m) not in result.splitlines():raise ValueError((m,result[:300]))
    for f,v in hashes.items():
        if digest(out/f)!=v or digest(ROOT/f)!=v:raise ValueError('source changed: '+f)
    receipt=dict(modules=MODULES,public_declarations=len(checks),fresh_original_build=True,
                 external_packages='prebuilt, pinned Git revisions',replay='leanchecker from imports',
                 axiom_union=sorted({a for v in checks.values() for a in v}),
                 parser_controls='valid multiline and no-axiom, forbidden, truncated, missing, duplicate',
                 inputs=digest(out/'input.sha256'),finished=datetime.now(timezone.utc).isoformat())
    (out/'result.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(receipt)

if __name__=='__main__':main()
