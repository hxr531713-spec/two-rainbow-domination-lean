"""Make a shareable snapshot of this package alone, with a digest of every file."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile,ZIP_DEFLATED
import sys
base=Path(__file__).resolve().parents[1]
tag=sys.argv[1]
assert tag.isalnum()
dest=base/f'Rainbow6-{tag}.zip'
files=[f for d in ('scripts','FormalProof','docs','results') for f in (base/d).rglob('*')
       if f.is_file() and f.suffix in {'.py','.lean','.md','.json','.tex','.pdf','.txt','.csv'}]
files.extend(base/i for i in ['lake-manifest.json','lakefile.toml','lean-toolchain','.gitignore','README.md','FormalProof.lean'] if (base/i).exists())
with ZipFile(dest,'w',ZIP_DEFLATED) as z:
    digests=[]
    for f in sorted(files):
        path=f.relative_to(base).as_posix()
        data=f.read_bytes()
        z.writestr('Rainbow6/'+path,data)
        digests.append(sha256(data).hexdigest()+'  '+path)
    z.writestr('Rainbow6/SHA256SUMS','\n'.join(digests)+'\n')
with ZipFile(dest) as z:
    assert z.testzip() is None
    print(dest, len(files), dest.stat().st_size, sha256(dest.read_bytes()).hexdigest())
