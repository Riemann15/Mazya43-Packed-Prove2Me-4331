"""Prepare the reusable packed-certificate proofs for Prove2Me.
Does not include generated multi-megabyte numerical certificates or contact
Prove2Me. --validate runs the split proof checks in the pinned lake environment.
"""
import argparse,hashlib,json,os,re,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
STAGE=ROOT/"generic_split"
ORIG=STAGE/"original"
PIN="0df444a360eaa60ab8c11dca51a86af692955474"
SOURCE="https://github.com/Riemann15/Mazya43-Lame-Lean/blob/3bdc4455565417fdad84c1e3f4faa4cee0bf80b9/packed/"
SCOPE="Reusable exact integer-polynomial and frequency-index mathematics for the finite Lamé certificate, not a complete PDE disproof."
MODS=[
 ("PackedBasic","Mazya43Packed","RafikMazya43_PackedBasic",0,[],""),
 ("PackedMath","Mazya43PackedMath","RafikMazya43_PackedMath",9,[],"open scoped BigOperators"),
 ("TreeMath","Mazya43TreeMath","RafikMazya43_TreeMath",23,["RafikMazya43_PackedBasic","RafikMazya43_PackedMath"],"open Mazya43Packed Mazya43PackedMath Polynomial\nopen scoped BigOperators"),
 ("FrequencyBridge","Mazya43Frequency","RafikMazya43_Frequency",8,["RafikMazya43_PackedBasic","RafikMazya43_PackedMath","RafikMazya43_TreeMath","RafikMazya43_Fourier"],"open Mazya43Packed Mazya43TreeMath Mazya43PackedMath Mazya43Fourier\nopen Polynomial MeasureTheory\nopen scoped BigOperators"),
]
RENAMES={"zero_iff_index₂":"zero_iff_index2","zero_iff_index₃":"zero_iff_index3"}
DECL=re.compile(r"^(?:theorem |def |abbrev |instance |inductive |structure )",re.M)
THM=re.compile(r"^theorem (\S+)")
ALLOWED={"propext","Classical.choice","Quot.sound"}
def read(p):return p.read_text(encoding="utf-8")
def write(p,s):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(s,encoding="utf-8",newline="\n")
def jwrite(p,o):write(p,json.dumps(o,ensure_ascii=False,indent=2)+"\n")
def lp(n):return STAGE/(n.replace(".","/")+".lean")
def defmod(n):return "Definitions.Def_"+n
def thmmod(n):return "Theorems.Thm_"+n.replace(".","_")
def blocks(text):
    # First top-level end or axiom audit marks the conclusion of declarations.
    text=re.split(r"\n(?:end(?: |\n)|#print axioms )",text,1)[0]
    spans=list(DECL.finditer(text))
    for i,m in enumerate(spans):
        end=spans[i+1].start() if i+1<len(spans) else len(text)
        raw=text[m.start():end].rstrip()
        raw=re.split(r"\n(?:/[-]|--)",raw,1)[0].rstrip()
        yield raw,text.count("\n",0,m.start())+1
def imports(text):return [r for r in text.splitlines() if r.startswith("import Mathlib.") or r=="import Std"]
def dedup(xs):return list(dict.fromkeys(xs))
def prepare():
    hashes=json.loads(read(ROOT/"source_hashes.json"))
    for fn,expected in hashes.items():
        if hashlib.sha256((ROOT/fn).read_bytes()).hexdigest()!=expected:raise SystemExit("Source hash mismatch: "+fn)
    if read(ROOT/"analytic/lean-toolchain").strip()!="leanprover/lean4:v4.33.1":raise SystemExit("Wrong toolchain")
    mf=json.loads(read(ROOT/"analytic/lake-manifest.json"))
    if next(p for p in mf["packages"] if p["name"]=="mathlib")["rev"]!=PIN:raise SystemExit("Wrong Mathlib revision")
    # Exactly reconstruct the already accepted private Fourier definition
    # bundle (no duplicate creation); original generator preserved this order.
    fourier=read(ROOT/"analytic/FourierBridge.lean")
    f_imports=imports(fourier)
    f_def="\n".join(f_imports+["","set_option autoImplicit false","open MeasureTheory","open scoped BigOperators","namespace Mazya43Fourier","noncomputable section",""])+"\n"+"\n\n".join(d for d,_ in blocks(fourier) if not THM.match(d))+"\n\nend\nend Mazya43Fourier\n"
    write(lp(defmod("RafikMazya43_Fourier")),f_def)
    existing={"definition_name":"RafikMazya43_Fourier","definition":f_def,"env":PIN,"private":True}
    write(ORIG/"FourierBridge.lean",fourier)
    bundles=[];records=[];math=[]
    for mod,ns,bundle,count,req,opens in MODS:
        text=read(ROOT/"packed"/(mod+".lean"))
        write(ORIG/(mod+".lean"),text)
        declarations=list(blocks(text))
        theorems=[(d,line) for d,line in declarations if THM.match(d)]
        if len(theorems)!=count:raise SystemExit("Unexpected count: "+mod)
        math=dedup(math+imports(text))
        if mod=="FrequencyBridge":math=dedup(math+f_imports)
        imp=dedup(math+["import "+defmod(x) for x in req])
        # Keep PackedBasic's executable defs computable, and the polynomial
        # definitions in their original noncomputable sections.
        pre=imp+["","set_option autoImplicit false","namespace "+ns]
        if opens:pre.append(opens)
        if mod in ("TreeMath","FrequencyBridge"):pre.append("noncomputable section")
        pre.append("")
        code="\n".join(pre)+"\n"+"\n\n".join(d for d,_ in declarations if not THM.match(d))+"\n\n"
        if mod in ("TreeMath","FrequencyBridge"):code+="end\n"
        code+="end "+ns+"\n"
        write(lp(defmod(bundle)),code)
        bundles.append({"definition_name":bundle,"definition_title":ns+" reusable definitions","definition":code,
                        "natural_language_statement":SCOPE,"source":SOURCE+mod+".lean","env":PIN,"private":True,
                        "tags":["mazya43-lame-polynomial-zeraoulia"]})
        for d,line in theorems:
            m=THM.match(d); short=m[1]; old=ns+"."+short; name=ns+"."+RENAMES.get(short,short)
            raw=d[m.end():]
            # The explicit 'let' bindings inside readDigit_shift's statement
            # are not proof boundaries. Two TreeMath lemmas use term proofs.
            sep=re.search(r" := (?=by\b)| :=\n(?=  ⟨)",raw)
            if not sep:raise SystemExit("Unrecognized proof boundary: "+old)
            head=raw[:sep.start()]
            proof=raw[sep.start()+3:]
            for src,dst in RENAMES.items():proof=proof.replace(src,dst)
            deps=[]
            for r in records:
                names={r["original_name"].rsplit(".",1)[1],r["name"].rsplit(".",1)[1]}
                if any(re.search(r"(?<!\w)"+re.escape(n)+r"(?!\w)",head+proof) for n in names):deps.append(r["name"])
            p=dedup(imp+["import "+defmod(bundle)]+["import "+thmmod(x) for x in deps])
            p+=["","set_option autoImplicit false","open "+ns]
            if opens:p.append(opens)
            preamble="\n".join(p)+"\n\n"
            statement="theorem "+name+head+" := by sorry"
            write(lp(thmmod(name)),preamble+"theorem "+name+head+" :="+proof+"\n")
            write(STAGE/"Solutions"/("Sol_"+name.replace(".","_")+".lean"),preamble+"theorem solution"+head+" :="+proof+"\n")
            records.append({"name":name,"original_name":old,"original_module":mod,"source_line":line,
                            "formal_statement":statement,"preamble":preamble,"dependencies":deps,
                            "audited_milestone":bool(re.search(r"^#print axioms "+re.escape(short)+r"$",text,re.M)),
                            "env":PIN,"private":True})
    if len(records)!=40 or sum(r["audited_milestone"] for r in records)!=22:raise SystemExit("Unexpected audit counts")
    plan={"mathlib_rev":PIN,"source_hashes":hashes,"required_existing_definition":existing,
          "definitions":bundles,"theorems":records}
    jwrite(STAGE/"plan.json",plan)
    print("GENERIC SPLIT PREPARED: 4 new bundles, 1 existing Fourier bundle, 40 proofs (22 audited milestones + 18 helpers).",flush=True)
    return plan

def validate(plan):
    env0=os.environ.copy()
    inherited=[str((Path.cwd()/e).resolve()) for e in env0.get("LEAN_PATH","").split(os.pathsep) if e]
    def local_env(directory):
        env=env0.copy();env["LEAN_PATH"]=os.pathsep.join([str(directory)]+inherited);return env
    with (ROOT/"packed_generic_verification.txt").open("w",encoding="utf-8") as f:
        def emit(s):print(s,flush=True);f.write(s+"\n");f.flush()
        def run(p,dir=STAGE,output=None):
            args=["lean","--root="+str(dir)]
            if output is not None:args+=["-o",str(output)]
            args+=[str(p)]
            proc=subprocess.run(args,cwd=dir,env=local_env(dir),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
            if proc.stdout.strip():emit(proc.stdout.rstrip())
            if proc.returncode:raise SystemExit("Lean failed: "+str(p))
            return proc.stdout
        def audit(out,n):
            m=re.search(r"'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",out)
            if m:
                axes={x.strip() for x in m[1].split(",") if x.strip()}
                if not axes<=ALLOWED:raise SystemExit("Unexpected axioms: "+n)
            elif "'"+n+"' does not depend on any axioms" not in out:raise SystemExit("Missing axiom audit: "+n)
        for mod in ["FourierBridge"]+[m[0] for m in MODS]:
            emit("ORIGINAL: "+mod)
            p=ORIG/(mod+".lean");run(p,ORIG,p.with_suffix(".olean"))
        for b in [plan["required_existing_definition"]]+plan["definitions"]:
            p=lp(defmod(b["definition_name"]));emit("DEFINITION: "+b["definition_name"]);run(p,output=p.with_suffix(".olean"))
        solution_types={}
        for i,r in enumerate(plan["theorems"],1):
            n=r["name"];emit(f"THEOREM {i}/40: {n}")
            p=lp(thmmod(n));original=read(p);write(p,original+"\n#print axioms "+n+"\n")
            try:audit(run(p,output=p.with_suffix(".olean")),n)
            finally:write(p,original)
            sol=STAGE/"Solutions"/("Sol_"+n.replace(".","_")+".lean")
            t=STAGE/"AuditSolution.lean";outtype=STAGE/"solution_type.txt"
            tail=("\n#print axioms solution\nopen Lean Meta\n"
                  "set_option pp.fullNames true\nset_option pp.universes true\nset_option pp.explicit true\nset_option pp.notation false\n"
                  "run_meta do\n  let ci ← getConstInfo `solution\n  let t ← ppExpr ci.type\n  IO.FS.writeFile "+json.dumps(str(outtype))+" t.pretty\n")
            write(t,read(sol)+tail);audit(run(t),"solution");solution_types[n]=read(outtype)
        def typefile(imps,names,out):
            ls=["import "+x for x in imps]+["","open Lean Meta","set_option pp.fullNames true","set_option pp.universes true","set_option pp.explicit true","set_option pp.notation false","run_meta do"]
            ls+=["  let names : List Name := ["+", ".join("`"+n for n in names)+"]",
                 "  let mut fields : Array (String × Json) := #[]",
                 "  for n in names do","    let ci ← getConstInfo n","    let t ← ppExpr ci.type",
                 "    fields := fields.push (n.toString, Json.str t.pretty)",
                 "  IO.FS.writeFile "+json.dumps(str(out))+" (Json.mkObj fields.toList).pretty"]
            return "\n".join(ls)+"\n"
        rs=plan["theorems"];a=STAGE/"original_types.json";b=STAGE/"split_types.json"
        p=ORIG/"AuditTypes.lean";write(p,typefile([m[0] for m in MODS],[r["original_name"] for r in rs],a));run(p,ORIG)
        p=STAGE/"AuditTypes.lean";write(p,typefile([thmmod(r["name"]) for r in rs],[r["name"] for r in rs],b));run(p)
        aa=json.loads(read(a));bb=json.loads(read(b))
        for r in rs:
            if not aa[r["original_name"]]==bb[r["name"]]==solution_types[r["name"]]:
                raise SystemExit("TYPE MISMATCH: "+r["name"])
        jwrite(STAGE/"solution_types.json",solution_types)
        emit("GENERIC SPLIT VERIFICATION SUCCESS: 4 new bundles, 40 named proofs, 40 solutions, 40 matching types.")
        emit("22 audited milestones plus 18 supporting lemmas; no nonstandard proof axioms. No Prove2Me submissions.")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--validate",action="store_true");args=p.parse_args()
    plan=prepare()
    if args.validate:validate(plan)
