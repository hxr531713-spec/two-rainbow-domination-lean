"""Optional early discovery heuristic. A miss means UNKNOWN, never infeasible.
The normal run now starts at the proven bound. Use --explore for the original
weaker starting bound and unrestricted branching order (slow). Exact exclusion
of the first four budgets for n=10,16,22 is implemented in exact_small.py.
"""
from functools import cache
from itertools import product
from pathlib import Path
import json,sys
from verify_conjecture import ok, wt, show, triples

@cache
def columns(k):
    return [c for c in product(range(4),repeat=6) if wt(c)==k]
@cache
def succ(a,b,k):
    need=tuple(0 if v else (3 ^ (a[r] | b[r-1] | b[(r+1)%6])) for r,v in enumerate(b))
    if wt(need)>k:
        return ()
    if wt(need)==k:
        return (need,)
    return tuple(c for c in columns(k) if all(m&x==m for m,x in zip(need,c)))

def witness(n,extra,explore=False):
    """Heuristic restriction to heavy and normal columns with a normal initial pair."""
    preferred=[(tuple(map(int,x)),tuple(map(int,y))) for x,y in
               [('020020','001001'),('200100','010020'),('200200','001001')]]
    options=list(product(columns(2),repeat=2))
    for a,b in options if explore else preferred+options:
        if not succ(a,b,2):
            continue
        @cache
        def extend(l,r,length,left):
            if not length:
                return () if left==0 and ok(l,r,a) and ok(r,a,b) else None
            for d in ([left] if not explore and length==1 else range(left+1)):
                for c in succ(l,r,2+d):
                    tail=extend(r,c,length-1,left-d)
                    if tail is not None:
                        return (c,)+tail
            return None
        ans=extend(a,b,n-2,extra)
        if ans is not None:
            return (a,b)+ans
    return None

def run(n,explore=False):
    # R6.rainbow_lower is the first bound. R6.four_lower supplies the later improvement.
    lower=2*n+(2 if n%3 else 0)
    if not explore and n%6==4:
        lower=2*n+4
    for target in range(lower,2*n+5):
        w=witness(n,target-2*n,explore)
        if w is None:
            continue
        if not (len(w)==n and all(ok(*t) for t in triples(w)) and sum(map(wt,w))==target):
            raise ValueError('Invalid witness')
        return dict(n=n,lower=lower,upper=target,exact=lower==target,word=list(map(show,w)))
    return dict(n=n,lower=lower,upper=None,exact=False)

if __name__=='__main__':
    results=[]
    explore='--explore' in sys.argv
    for n in ([10] if explore else [10,16,22,28,34,40]+[i for i in range(6,26) if i%6!=4]):
        rec=run(n,explore)
        print(n,rec['lower'],rec['upper'],rec.get('word',[]) if n<23 else '',flush=True)
        results.append(rec)
    (Path(__file__).resolve().parents[1]/'results'/('explore.json' if explore else 'experiments.json')).write_text(
        json.dumps(results,indent=2)+'\n',encoding='utf8')
