"""Offline audit of the paper-specific Lean sources. Python >= 3.10."""
from pathlib import Path
import library
import os,sys,subprocess,tempfile,hashlib,re,shutil,argparse,json
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED

HERE=Path(__file__).resolve().parent
REV="fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
DENSITY="7F2FD6848CD6951FFCD5848BF6C2359DCA046414C107AD6007FBEF034BCCBF60"
ALLOWED={"propext","Classical.choice","Quot.sound"}
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest().upper()
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--formal",type=Path,required=True)
    parser.add_argument("--jobs",type=int,default=3)
    args=parser.parse_args()
    base=args.formal.resolve()
    packages=base/".lake"/"packages"
    lean=base/".tools"/"elan"/"toolchains"/"leanprover--lean4---v4.36.0"/"bin"/"lean.exe"
    rev=next(e for e in json.loads((base/"lake-manifest.json").read_text(encoding="utf-8-sig"))["packages"] if e["name"]=="mathlib")["rev"]
    req(rev==REV,f"Unexpected mathlib revision {rev}")
    print("mathlib manifest",rev,flush=True)
    files={s.stem:s for s in HERE.glob("Elastic*.lean") if s.stem not in {"ElasticRankDensity","ElasticAE"}}
    req("ElasticAudit" in files,"Missing ElasticAudit")
    req(len(files)==192,"Expected the 191 E1 modules and their audit file")
    with tempfile.TemporaryDirectory(prefix="verify-",dir=HERE) as folder:
        tmp=Path(folder)
        cache=[q/".lake"/"build"/"lib"/"lean" for q in sorted(packages.iterdir()) if q.is_dir()]
        env=dict(os.environ,TEMP=str(tmp),TMP=str(tmp),LEAN_PATH=os.pathsep.join(map(str,[tmp]+[p for p in cache if p.is_dir()])),LEAN_NUM_THREADS="2")
        def run(*cmd):
            p=subprocess.run([str(lean),*map(str,cmd)],cwd=tmp,env=env,text=True,encoding="utf-8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            req(p.returncode==0,p.stdout)
            return p.stdout.strip()
        version=run("--version")
        print(version,flush=True)
        req("4.36.0" in version,"Expected Lean 4.36.0")
        dep=packages/"mathlib"/"Mathlib"/"MeasureTheory"/"Function"/"ContinuousMapDense.lean"
        req(sha(dep)==DENSITY,"Unexpected mathlib dependency hash")
        print("Unmodified local dependency as ElasticRankDensity",DENSITY,flush=True)
        shutil.copyfile(dep,tmp/"ElasticRankDensity.lean")
        run("-j2","-o","ElasticRankDensity.olean","ElasticRankDensity.lean")
        complete={"ElasticRankDensity"}
        def build_ae():
            library.build(packages/"mathlib",tmp,env,lean,jobs=2)
            pins=json.loads((HERE/"mathlib-files.json").read_text())
            actual=json.loads((tmp/"mathlib-files.json").read_text())
            req(all(pins.get(n)==s for n,s in actual.items()),"Pinned supplemental mathlib sources differ")
            run("-j2","-o","ElasticAE.olean","ElasticAE.lean")
            return ""
        deps={}
        for n,f in files.items():
            t=f.read_text(encoding="utf-8-sig")
            req(not re.search(r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)?(?:axiom|unsafe|opaque|sorry|admit|native_decide)\b",t),f"Inspect {n}")
            deps[n]=set(re.findall(r"(?m)^import (Elastic\w+)\s*$",t))
            shutil.copyfile(f,tmp/f.name)
        def build(n):
            return run("-j2","-DwarningAsError=true","-o",n+".olean",n+".lean")
        outputs={}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            tasks={pool.submit(build_ae):"ElasticAE"}
            while tasks or deps:
                for n in sorted(deps):
                    if deps[n] <= complete:
                        tasks[pool.submit(build,n)]=n
                        deps.pop(n)
                req(tasks,f"Missing dependency or dependency cycle {deps}")
                for task in wait(tasks,return_when=FIRST_COMPLETED).done:
                    n=tasks.pop(task)
                    outputs[n]=task.result()
                    complete.add(n)
                    print("OK",n,sha(tmp/(n+".lean")),flush=True)
        audit=files["ElasticAudit"].read_text(encoding="utf-8")
        expected=set(re.findall(r"(?m)^#print axioms (\S+)",audit))
        reports=outputs["ElasticAudit"]
        print(reports)
        req("Project dependency scan for Elastic.Verified.full passed" in reports,"Missing dependency check")
        got=set()
        for n,ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",reports):
            got.add(n)
            req(set(x.strip() for x in ax.split(",") if x.strip())<=ALLOWED,f"Unexpected axiom in {n}: {ax}")
        got.update(re.findall(r"'([^']+)' does not depend on any axioms",reports))
        req(len(expected)==786 and got==expected,f"Missing or extra axiom checks {expected ^ got}")
        shutil.copyfile(HERE/"Replay.lean",tmp/"Replay.lean")
        print("Replay source",sha(tmp/"Replay.lean"),flush=True)
        replay=run("-j2","-DwarningAsError=true","--run","Replay.lean")
        print(replay,flush=True)
        req("PASS: project replay in the Lean kernel." in replay,"Missing kernel replay")
        print(f"PASS: {len(files)-1} proof modules and one audit module. {len(got)} named public theorems use only permitted axioms.")
        print("Theorem Elastic.Verified.full contains both the quasiconvex and barycentric hull equalities. See the scope note.")
if __name__=="__main__":
    main()
