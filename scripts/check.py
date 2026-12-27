"""Run from any directory. Python 3.10+, elan with the pinned Lean toolchain."""
from pathlib import Path
from hashlib import sha256
import os, re, sys, subprocess

base=Path(__file__).resolve().parents[1]
os.chdir(base)
if not __debug__:
    raise RuntimeError("Use Python without -O")
sys.stdout.reconfigure(encoding="utf8")
def run(*cmd):
    print(">",*cmd,flush=True)
    p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf8",errors="replace")
    if p.returncode or "warning:" in p.stdout:
        print(p.stdout)
        raise RuntimeError(f"check failed or warned: {cmd}")
    return p.stdout

for filename in ("verify_conjecture.py","audit_graph.py","exact_small.py","review.py"):
    run(sys.executable, "scripts/"+filename)
report=[run("lake","env","lean","--version").strip()]
files=[Path("FormalProof.lean"),*sorted(Path("FormalProof").glob("*.lean"))]
decl=[]
for f in files:
    raw=f.read_bytes()
    src=raw.decode("utf8")
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|ofReduceBool|implemented_by|extern)\b",src):
        raise ValueError("Untrusted token in "+str(f))
    decl.extend(re.findall(r"^(?:theorem|lemma)\s+(\w+)",src,re.M))
    report.append(sha256(raw).hexdigest()+"  "+f.as_posix())
required={'main_theorem','phase_one','phase_two','weak_lower','four_lower','torus_classification',
          'italian_and_two_domination','prism_classification','four_columns_example'}
if required-set(decl) or len(decl)!=len(set(decl)):
    raise ValueError('Theorem inventory changed')
run("lake","build")
run("lake","env","lean","FormalProof/Lemmas.lean")
audit=Path(".lake")/"AuditAll.lean"
audit.write_text("import FormalProof\n"+"".join(f"#print axioms R6.{d}\n" for d in decl),encoding='utf8')
out=run("lake","env","lean",str(audit))
approved={"Classical.choice","propext","Quot.sound"}
for d in decl:
    m=re.search(r"'R6\."+re.escape(d)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",out)
    if not m:
        raise ValueError("missing declaration "+d)
    deps={s.strip() for s in (m.group(1) or "").split(',') if s.strip()}
    if deps-approved:
        raise ValueError((d,deps-approved))
    report.append(m.group(0))
report.append(f"PASS: {len(decl)} theorem declarations checked, no additional axioms.")
if "--fresh" in sys.argv:
    run("lake","env","leanchecker","--fresh","FormalProof")
    report.append("PASS: lake env leanchecker --fresh FormalProof")
Path("results/axiom-audit.txt").write_text("\n".join(report)+"\n",encoding='utf8')
print(*report[-2:],sep='\n')
