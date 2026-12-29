"""Lean 4.36.0, no Lake, no network and no previous project oleans."""
from pathlib import Path
import argparse,datetime,hashlib,json,os,re,shutil,subprocess,sys,tempfile,time
from check_replay import named,require,ALLOW

root=Path(__file__).resolve().parent
mods='Game Base Rigid Edges Angles Band Compress Main Sharp Tables Answer'.split()
def path(m):
    return Path(*m.split('.')).with_suffix('.lean')
def sha(f):
    with f.open('rb') as fp:return hashlib.file_digest(fp,'sha256').hexdigest()
def iso():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def run():
    ap=argparse.ArgumentParser()
    ap.add_argument('--bin',type=Path,required=True,help='Lean distribution bin folder with leanchecker')
    ap.add_argument('--logs',type=Path,required=True,help='new log directory')
    ap.add_argument('--work',type=Path)
    a=ap.parse_args()
    logs=a.logs.resolve()
    logs.mkdir(parents=True,exist_ok=False)
    bindir=a.bin.resolve(strict=True)
    exe=bindir/('lean.exe' if os.name=='nt' else 'lean')
    checker=bindir/('leanchecker.exe' if os.name=='nt' else 'leanchecker')
    os.chdir(root)
    inputs=[path(m) for m in mods]+[Path(k) for k in ['Replay.lean','lean-toolchain','check_replay.py','verify.py']]
    require(set(root.rglob('*.lean'))=={root/p for p in inputs if p.suffix=='.lean'},'lean files')
    ns=[n for m in mods for u,b,n in named(m) if not b]
    private=[n for m in mods for u,b,n in named(m) if b]
    require(len(ns)==len(set(ns)) and 'Liu.answer' in ns,'inventory')
    origins={p.as_posix():sha(root/p) for p in inputs}
    rec=dict(start=iso(),status='INCOMPLETE',commands=[],inputs=origins,order=mods,
        python=sys.version.split()[0],lean_sha256=sha(exe),checker_sha256=sha(checker),objects={},
        public=len(ns),private=len(private))
    def save():(logs/'run.json').write_bytes((json.dumps(rec,ensure_ascii=False,indent=2)+'\n').encode())
    save()
    with tempfile.TemporaryDirectory(prefix='tri-pure-',dir=a.work) as folder:
        d=Path(folder).resolve()
        require(not list(d.iterdir()),'build not empty')
        env={k:v for k,v in os.environ.items() if not k.upper().startswith(('LEAN_','LAKE_'))}
        env.update(LEAN_PATH=str(d),LEAN_SRC_PATH=str(d),LEAN_NUM_THREADS='1',PATH=str(bindir)+os.pathsep+env['PATH'])
        for f in inputs:
            (d/f).parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(root/f,d/f)
            require(sha(d/f)==origins[f.as_posix()],str(f))
        for m in mods:
            src=(d/path(m)).read_text(encoding='utf8')
            require(not re.search(r'\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|extern|implemented_by|trustCompiler|ofReduceBool|ofReduceNat|run_tac|partial|opaque|elab|macro|run_cmd|skipKernelTC)\b',src),m)
        def invoke(tag,bin,*args):
            start=time.monotonic()
            p=subprocess.run([str(bin),*args],cwd=d,env=env,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            out=p.stdout.decode('utf8','strict').replace('\r\n','\n')
            err=p.stderr.decode('utf8','replace').replace('\r\n','\n')
            rec['commands'].append(dict(name=tag,cmd=[bin.name,*args],exit=p.returncode,stderr_bytes=len(p.stderr),
              stdout_bytes=len(p.stdout),seconds=round(time.monotonic()-start,3)))
            for stream,ext in ((out,'.txt'),(err,'.stderr')):
                if stream:(logs/(tag+ext)).write_bytes(stream.replace(str(d),'<stage>').encode())
            save()
            print(tag,p.returncode,'stderr',len(p.stderr),'time',rec['commands'][-1]['seconds'],flush=True)
            require(not err and p.returncode==0 and not re.search(r'\b(error|warning):|uncaught exception|sorryAx|declaration uses',out,re.I),tag+'\n'+err[-900:]+'\n'+out[-1500:])
            return out
        ver=invoke('version',exe,'--version')
        require('version 4.36.0,' in ver and '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in ver,'toolchain')
        opts=['-j1','-DwarningAsError=true']
        for m in mods:
            f=path(m); obj=f.with_suffix('.olean')
            invoke(m,exe,*opts,'-o',obj.as_posix(),f.as_posix())
            rec['objects'][m]=sha(d/obj)
        require(set(d.rglob('*.olean'))=={d/path(m).with_suffix('.olean') for m in mods},'unexpected olean')
        definitions=['Liu.'+x for x in ('Rule Word SG Tri Period Pure Sub Tab AtMost Minimal Shortest3 Grid Low Setup Band Touch Pack Five '
          'AngleA AngleB SmallAngleA SmallAngleB Cases Classification Rows PublishedPeriods cell seq shortRule longRule '
          'InRows Bound Unbounded').split()]
        audit='import Answer\n\n'+'\n'.join('#print '+n for n in definitions)+'\n'
        audit+='\n'.join('#check '+n+'\n#print axioms '+n for n in ns)+'\n'
        (d/'Audit.lean').write_bytes(audit.encode())
        txt=invoke('audit',exe,*opts,'Audit.lean')
        rows=re.findall(r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",txt)
        require([n for n,_ in rows]==ns,'missing audit')
        seen={s.strip() for n,v in rows for s in v.split(',') if s.strip()}
        require(seen<=ALLOW,'axioms')
        rec['axioms']=sorted(seen)
        log=invoke('replay',Path(sys.executable),'-B','-X','utf8','check_replay.py','Answer',*mods)
        require('internal stderr_bytes=0' in log and 'replay exit 0' in log,'replay exit')
        rec['summary']=log.strip().splitlines()[-1]
        require(rec['summary'].startswith('REPLAY PASS modules='+str(len(mods))+' ') and
          'public='+str(len(ns))+' private='+str(len(private))+' ' in rec['summary'],'independent counts')
        print(rec['summary'],flush=True)
        shutil.copyfile(d/'inventory.tsv',logs/'inventory.tsv')
        chk=invoke('fresh',checker,'--fresh','--verbose','Answer')
        require('replaying Answer with --fresh' in chk,'fresh checker')
        for m in mods:require(sha(d/path(m).with_suffix('.olean'))==rec['objects'][m],m)
        for f in inputs:require(sha(root/f)==sha(d/f)==origins[f.as_posix()],str(f))
        rec.update(status='PASS',end=iso())
        save()
        print('PASS fresh plus per-declaration replay',flush=True)
if __name__=='__main__':run()
