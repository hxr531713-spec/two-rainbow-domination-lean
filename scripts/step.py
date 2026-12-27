"""One declaration per edit. Stop the moment a single Lean invocation fails."""
from pathlib import Path
import subprocess as sp, sys, re, time
from concurrent.futures import ThreadPoolExecutor
sys.stdout.reconfigure(encoding="utf8")
mod=sys.argv[1]
src=Path("FormalProof")/(mod+".lean")
end="\n\nend R6\n"
lib=Path(".lake/build/lib/lean/FormalProof")
lib.mkdir(parents=True,exist_ok=True)
cp=Path("docs/03_progress_checkpoint.md")
def run(*args):
    p=sp.run(['lake','env','lean',*args],stdout=sp.PIPE,stderr=sp.STDOUT,encoding='utf8',errors='replace')
    if p.stdout: print(p.stdout[:3800],flush=True)
    if p.returncode: sys.exit(p.returncode)
for part in sys.stdin.buffer.read().decode("utf-8-sig").strip().split("\n---\n"):
    part=part.strip()
    prev=src.read_text(encoding='utf8').removesuffix(end).rstrip()
    if part.startswith("@@"):
        prev=prev[:prev.rindex('\n\n')]
        part=part[2:].strip()
    decl=re.findall(r'^(?:abbrev|def|lemma|theorem|structure|inductive) (\w+)',part,re.M)
    assert len(decl)==1, decl
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',part)
    src.write_text(prev+'\n\n'+part+end,encoding='utf8')
    start=time.monotonic()
    if mod!='Lemmas':
        with ThreadPoolExecutor(max_workers=2) as pool:
            other=pool.submit(run,'-o',str(lib/(mod+'.olean')),src.as_posix())
            run('FormalProof/Lemmas.lean')
            other.result()
    else:
        run('FormalProof/Lemmas.lean')
    with cp.open('a',encoding='utf8') as f:
        f.write(f'\n- {mod} · {decl[0]} ✓')
    print(decl[0],round(time.monotonic()-start,2),flush=True)
