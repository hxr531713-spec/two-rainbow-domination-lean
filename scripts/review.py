"""Read the manuscript's actual table, check all joins, and test the prism interpretation.
Optional --milp uses scipy.optimize.milp as an independent numerical cross-check.
"""
from pathlib import Path
from itertools import product
import json, re, sys
base=Path(__file__).resolve().parents[1]
if not __debug__:
    raise RuntimeError("Run without -O")
tex=(base/'docs/paper/main.tex').read_text(encoding='utf-8')
cols={}
needs={}
def unpack(s):
    return tuple(map(int,s))
def weight(u):
    return sum(x.bit_count() for x in u)
def req(c):
    return tuple(0 if x else 3^(c[r-1]|c[(r+1)%6]) for r,x in enumerate(c))
def fmt(c):
    return ''.join(map(str,c))

for name,lab,hor,w in re.findall(r'\$([A-M])\$ & \\texttt\{(\d{6})\} & \\texttt\{(\d{6})\} & (\d)',tex):
    v=unpack(lab)
    assert max(v)<=3 and req(v)==unpack(hor) and weight(v)==int(w)
    cols[name]=v
    needs[name]=unpack(hor)
assert len(cols)==13
def pattern(n):
    if n%3==0:
        return 'IJK'*(n//3),0
    if n%3==2:
        return 'IJK'*(n//3)+'IL',2
    if n%6==1:
        return 'ABCDE'+'FGAHDE'*((n-7)//6)+'FG',2
    return 'AGFEDH'*(n//6)+'AGFM',4

def closed(n,p):
    r,j,c=p
    return [p,((r-1)%6,j,c),((r+1)%6,j,c),(r,(j+1)%n,c),(r,(j-1)%n,c),(r,j,1-c)]
def vertices(n):
    return list(product(range(6),range(n),range(2)))
def check(n):
    word,extra=pattern(n)
    assert len(word)==n
    D={(r,j,c) for r,j,c in vertices(n) if cols[word[j]][r]&(1<<c)}
    assert len(D)==2*n+extra
    assert all(any(v in D for v in closed(n,p)) for p in vertices(n))
    tail=([],[(0,2)],[(0,),(1,2)])[n%3]
    sets=[(0,),(1,),(2,)]*(n//3)+tail
    S={(r,j) for r,j in product(range(6),range(n)) if r%3 in sets[j]}
    assert len(S)==2*n+2*bool(n%3)
    for r,j in product(range(6),range(n)):
        if (r,j) not in S:
            assert len(S & {((r+1)%6,j),((r-1)%6,j),(r,(j-1)%n),(r,(j+1)%n)})>=2
    return {word[j-1]+word[j]+word[(j+1)%n] for j in range(n)}

def optimize(n):
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    V=vertices(n)
    ids={p:i for i,p in enumerate(V)}
    A=np.zeros((len(V),len(V)))
    for i,p in enumerate(V):
        for v in closed(n,p):
            A[i,ids[v]]=1
    lo=np.zeros(len(V))
    lo[0]=1  # Nonempty optimum. Torus translations and layer exchange act transitively.
    ans=milp(np.ones(len(V)),integrality=1,bounds=Bounds(lo,1),
             constraints=LinearConstraint(A,1,np.inf),options={'mip_rel_gap':0.0})
    assert ans.success
    x=np.rint(ans.x)
    assert np.all(A@x>=1) and np.all((x==0)|(x==1))
    assert abs(ans.mip_dual_bound-x.sum())<1e-6
    assert int(x.sum())==(10 if n==4 else 2*n+pattern(n)[1])
    return dict(n=n,cost=int(x.sum()),dual=float(ans.mip_dual_bound),
                chosen=[p for i,p in enumerate(V) if x[i]])
if __name__=='__main__':
    tri=set().union(*(check(n) for n in range(6,151)))
    strict={}
    for t in sorted(tri):
        a,b,c=t
        outside=tuple(x|y for x,y in zip(cols[a],cols[c]))
        assert all(x&y==y for x,y in zip(outside,needs[b]))
        if outside!=needs[b]:
            strict[t]=fmt(outside)
    assert len(tri)==25 and len(strict)==7
    block=tex.split('including both cyclic joins.')[1].split('Indeed a triple')[0]
    assert set(re.findall(r'\b[A-M]{3}\b',block))==tri
    ex=tex.split('XUY & ABC')[1].split(r'\end{array}')[0]
    assert dict(zip(['ABC']+re.findall(r'\b[A-M]{3}\b',ex),re.findall(r'\d{6}',ex)))==strict
    data=dict(columns=len(cols),n_range=[6,150],triples=sorted(tri),strict_unions=strict)
    (base/'results/review.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    if '--milp' in sys.argv:
        import scipy
        out={'scipy':scipy.__version__,'results':[optimize(n) for n in [4,*range(6,17)]]}
        (base/'results/milp.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(data)
