"""Phase I, independent finite checks. Python >= 3.10, no external packages."""
from itertools import product
from collections import Counter, defaultdict, deque
from pathlib import Path
import json

def wt(c):
    return sum(x.bit_count() for x in c)
def ok(a,b,c):
    return all(v or a[r] | c[r] | b[r-1] | b[(r+1)%6] == 3
               for r,v in enumerate(b))
def show(c):
    return ''.join(map(str,c))
def triples(w):
    return [(w[i-1],b,w[(i+1)%len(w)]) for i,b in enumerate(w)]
def verify():
    if not __debug__:
        raise RuntimeError('Run without -O')
    cols = list(product(range(4), repeat=6))
    L, D = [[c for c in cols if wt(c)==s] for s in (2,3)]
    assert (len(L),len(D))==(66,220)
    # Sharp minimum total horizontal supply at each fixed central column.
    for b in cols:
        need = [0 if v else 3 ^ (b[r-1] | b[(r+1)%6]) for r,v in enumerate(b)]
        assert ok(need,b,[0]*6) and wt(need)+4*wt(b)>=12
    # Check the small slack argument even for unrealistically large columns.
    for a,b,c,d,e in product(range(13),repeat=5):
        delta = (a+4*b+c-12,b+4*c+d-12,c+4*d+e-12)
        if min(delta)>=0 and sum(delta)<=6:
            assert c>=2
    adj=defaultdict(list)
    for a,b,c in product(L,repeat=3):
        if ok(a,b,c):
            adj[a,b].append((b,c))
    assert sum(map(len,adj.values()))==144
    def reach(starts):
        seen={(s,0) for s in starts}
        todo=deque(seen)
        while todo:
            st,i=todo.popleft()
            for nxt in adj.get(st,()):
                u=nxt,(i+1)%3
                if u not in seen:
                    seen.add(u)
                    todo.append(u)
        return seen
    for st in adj:
        assert not any(s==st and r for s,r in reach([st]))
    hits=Counter()
    seeds=0
    for d,s in product(D,L):
        starts=[(s,t) for t in L if ok(d,s,t)]
        seeds+=len(starts)
        for (a,b),r in reach(starts):
            if ok(a,b,d) and ok(b,d,s):
                hits[r]+=1
    assert set(hits)=={0}
    # Every length-three walk has an antipodal middle support.
    walks=0
    for a,b in adj:
        for _,c in adj[a,b]:
            for _,d in adj.get((b,c),()):
                for _,e in adj.get((c,d),()):
                    w=[x.bit_count() for x in c]
                    assert w[:3]==w[3:]
                    walks+=1
    names=dict(zip('ABCDEFGH',map(lambda s:tuple(map(int,s)),
        '020020 100120 102100 002002 010010 200200 001001 100100'.split())))
    table={}
    for t in (0,1,2,3,17,1000):
        word='ABCDE'+'FGAHDE'*t+'FG'
        assert len(word)==7+6*t and sum(wt(names[x]) for x in word)==2*len(word)+2
        for key in set(triples(word)):
            a,b,c=(names[x] for x in key)
            assert ok(a,b,c)
            table[''.join(key)]=''.join('-' if v else str(a[r]|c[r]|b[r-1]|b[(r+1)%6]) for r,v in enumerate(b))
    return dict(weight2=len(L),weight3=len(D),normal_edges=144,three_step_walks=walks,
                starts=seeds,reachable_end_residues=dict(hits),upper_table=table)
def phase_two():
    from exact_small import check_witness, run
    run()
    for t in (1,2,3,17,100):
        for word,b in [
            ('200100 010020 002001 '.split()*t,0),
            ('200100 010020 002001 '.split()*t+['200100','012021'],2),
            ('020020 001001 200200 010010 002002 100100 '.split()*t+
             ['020020','001001','200200','330110'],4)]:
            assert check_witness(word)==2*len(word)+b
        X,Y,Z='100100 010010 001001'.split()
        for tail in ([],['101101'],[X,'011011']):
            f=[tuple(map(int,c)) for c in [X,Y,Z]*t+tail]
            assert all(2*b[r]+a[r]+c[r]+b[r-1]+b[(r+1)%6]>=2
                       for a,b,c in triples(f) for r in range(6))
            assert sum(map(sum,f))==2*len(f)+2*bool(tail)
    # Local diagonal inequality, with minimal left supply and an empty right side.
    # At each row this attains the smallest possible sum of specified indicators.
    for b in product(range(4),repeat=6):
        a=tuple(0 if v else 3^(b[r-1]|b[(r+1)%6]) for r,v in enumerate(b))
        for x,y in product((1,2),repeat=2):
            def L(i,w):
                return sum(bool(w[(i+r)%6] & (u if i%2 else 3-u))
                           for r,u in [(1,x),(4,y)])
            for i in range(6):
                assert wt(b)+L(i+1,a)>=2+L(i,b)+L(i+2,b)
    print("Phase II checks passed")

def prism():
    # All 4^5 local assignments, including a double label and a wholly empty star.
    for x,a,c,u,v in product(range(4),repeat=5):
        rdf=bool(x) or (a|c|u|v)==3
        dom=all(any(z&b for z in (x,a,c,u,v)) or x&(3-b) for b in (1,2))
        assert rdf==dom
    # A boundary warning. At n=4 the rule for n=6k+4 cannot be used with k=0.
    word=[tuple(map(int,x)) for x in "100010 003002 001003 020200".split()]
    assert all(ok(*t) for t in triples(word)) and sum(map(wt,word))==10
    print("Prism checks passed. n=4 admits weight 10.")

if __name__=='__main__':
    data=json.dumps(verify(),indent=2,sort_keys=True)
    print(data)
    (Path(__file__).resolve().parents[1]/'results/phase1.json').write_text(data+'\n',encoding='utf8')
    phase_two()
    prism()
