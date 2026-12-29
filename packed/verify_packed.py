"""Build actual generated Lean source and audit dependencies. No native_decide."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
ANALYTIC = ROOT.parent / 'analytic'
GEN = ['PackedG1', 'PackedG2', 'PackedG3', 'PackedH',
       'WitnessG1', 'WitnessG2', 'WitnessG3', 'WitnessH']
MODULES = [('PackedBasic',0)] + [(x,2) for x in GEN[:4]] + [
    (x,15) for x in GEN[4:]] + [('PackedCertificate',3), ('PackedMath',9),
    ('TreeMath',8), ('PackedPolynomial',12), ('FrequencyBridge',5)]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def main():
    if not (ANALYTIC / 'lakefile.toml').exists():
        sys.exit('Place the packed directory next to the repository analytic directory.')
    digest = hashlib.sha256((ROOT/'generated_sources.zip').read_bytes()).hexdigest()
    expected_digest = (ROOT/'generated_sources.sha256').read_text().split()[0]
    if digest != expected_digest:
        sys.exit('Generated source archive checksum mismatch')
    with tempfile.TemporaryDirectory(prefix='mazya43-packed-') as temp:
        build = Path(temp)
        with zipfile.ZipFile(ROOT/'generated_sources.zip') as z:
            if sorted(z.namelist()) != sorted(x+'.lean' for x in GEN):
                sys.exit('Unexpected generated source archive members')
            z.extractall(build)
        for module, count in MODULES:
            if module not in GEN:
                shutil.copy2(ROOT/(module+'.lean'), build)
        env = os.environ.copy()
        env['LEAN_PATH'] = str(build) + (os.pathsep + env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
        def lean(path, out):
            p = subprocess.run(['lake','env','lean','--root='+str(path.parent),
                '-o',str(out),str(path)], cwd=ANALYTIC, env=env,
                stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
            print(p.stdout, end='',flush=True)
            if p.returncode:
                sys.exit(f'Lean failed: {path.name}, exit {p.returncode}')
            return p.stdout
        # Compile the existing Fourier bridge so FrequencyBridge imports it.
        lean(ANALYTIC/'FourierBridge.lean',build/'FourierBridge.olean')
        total=0
        for module,count in MODULES:
            path=build/(module+'.lean')
            expected = set(re.findall(r'^#print axioms (\S+)',path.read_text(encoding='utf-8'),re.M))
            if len(expected)!=count:
                sys.exit(f'Incorrect expected audit count in {module}')
            print(f'=== {module} ===',flush=True)
            output=lean(path, build/(module+'.olean'))
            rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",output)
            rows += [(n,'') for n in re.findall(r"'([^']+)' does not depend on any axioms",output)]
            if len(rows)!=count or {n.rsplit('.',1)[-1] for n,a in rows}!=expected:
                sys.exit(f'Unexpected audited declarations in {module}')
            if any(not {x.strip() for x in a.split(',') if x.strip()}<=ALLOWED for n,a in rows):
                sys.exit(f'Nonstandard axiom in {module}')
            total+=count
        print(f'PASS: {total} new kernel-audited declarations. No full PDE theorem claimed.')

if __name__=='__main__':
    main()
