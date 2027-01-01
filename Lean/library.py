from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from pathlib import Path
import os,sys,subprocess,hashlib,re,json
def plan(root,stem,miss):
    name=stem.replace('.','/')
    if stem in miss or (root/'.lake/build/lib/lean'/(name+'.olean')).exists():return
    src=root/(name+'.lean')
    if not src.is_file():raise RuntimeError(name)
    rexp=r'^((?:public\s+)?(?:meta\s+)?import (?:all )?)(Mathlib\.[\w.]+)'
    s=src.read_text(encoding='utf8')
    deps=[name for _,name in re.findall(rexp,s,re.M)]
    miss[stem]=deps
    for d in deps:plan(root,d,miss)
def build(root,out,env,lean,jobs=3):
    miss={}
    plan(root,'Mathlib.Analysis.Calculus.Rademacher',miss)
    print('Missing modules',len(miss),flush=True)
    def local(n):return n.replace('Mathlib.','RadCache.',1)
    table={}
    for n,deps in miss.items():
        p=root/(n.replace('.','/')+'.lean')
        s=p.read_text(encoding='utf8')
        t=re.sub(r'^((?:public\s+)?(?:meta\s+)?import (?:all )?)(Mathlib\.[\w.]+)',lambda m:m[1]+(local(m[2]) if m[2] in miss else m[2]),s,flags=re.M)
        q=out/(local(n).replace('.','/')+'.lean')
        q.parent.mkdir(exist_ok=True,parents=True)
        if not q.exists() or q.read_text(encoding='utf8')!=t:q.write_text(t,encoding='utf8',newline='\n')
        table[n]=hashlib.sha256(p.read_bytes()).hexdigest()
    (out/'mathlib-files.json').write_text(json.dumps(table,indent=2),encoding='utf8')
    def check(n):
        p=local(n).replace('.','/')
        target=out/(p+'.olean')
        if target.exists() and target.stat().st_mtime>(out/(p+'.lean')).stat().st_mtime:return
        r=subprocess.run([str(lean),'-j2','-DautoImplicit=false','-DmaxSynthPendingDepth=3','-o',p+'.olean',p+'.lean'],env=env,cwd=out,text=True,encoding='utf-8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if r.returncode:raise RuntimeError(r.stdout[:1800])
    tasks={}
    deps={k:set(v)&set(miss) for k,v in miss.items()}
    done=set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while tasks or deps:
            for n in sorted(deps):
                if deps[n] <= done:
                    tasks[pool.submit(check,n)]=n
                    deps.pop(n)
            if not tasks:raise RuntimeError(deps)
            for fut in wait(tasks,return_when=FIRST_COMPLETED).done:
                n=tasks.pop(fut)
                fut.result()
                done.add(n)
                print("Mathlib",len(done),n,flush=True)
    (out/'ElasticAE.lean').write_text('import '+('RadCache.' if miss else 'Mathlib.')+'Analysis.Calculus.Rademacher\n',encoding='utf8',newline='\n')
if __name__=='__main__':build(Path(sys.argv[1]),Path.cwd(),dict(os.environ),'lean')
