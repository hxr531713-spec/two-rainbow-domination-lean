"""Independent exact width-six experiments. Run with Python >= 3.10.

No solver or external tables. See docs/exact-small.md for completeness.
"""
from functools import cache
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json
from pathlib import Path


def pack(col):
    return sum(x << (2*r) for r, x in enumerate(col))


def unpack(mask):
    return tuple((mask >> (2*r)) & 3 for r in range(6))


def need(col):
    """Two bits at r are colours an empty vertex still needs horizontally."""
    return pack(0 if x else 3 ^ (col[r-1] | col[(r+1) % 6])
                for r, x in enumerate(col))


COLUMNS = [[x for x in range(4096) if x.bit_count() == w] for w in range(13)]
NEED = [need(unpack(x)) for x in range(4096)]


def representative(mask):
    c = unpack(mask)
    swapped = tuple((0, 2, 1, 3)[x] for x in c)
    return min(pack(v[i:] + v[:i])
               for v in (c, c[::-1], swapped, swapped[::-1]) for i in range(6))


ROOTS = [sorted(set(map(representative, group))) for group in COLUMNS]


@cache
def extend(w, request):
    return tuple(x for x in COLUMNS[w] if x & request == request)


def possible(weights):
    """Fix the initial two columns, propagate last-pair states, close both ends."""
    for a in ROOTS[weights[0]]:
        for b in COLUMNS[weights[1]]:
            states = {(a, b)}
            for w in weights[2:]:
                states = {(y, z) for x, y in states for z in extend(w, NEED[y] & ~x)}
                if not states:
                    break
            if any(not (NEED[y] & ~x & ~a) and not (NEED[a] & ~y & ~b)
                   for x, y in states):
                return True
    return False


def normalize(weights):
    """Pick one orientation and rotation. Start with a 1 if available."""
    opts = (w[j:]+w[:j] for w in (weights, weights[::-1]) for j in range(len(w)))
    return (min if 1 in weights else max)(opts)


def patterns(n, excess):
    """Enumerate every column-weight word up to dihedral symmetry."""
    assert n >= 6 and 0 <= excess <= 3
    seen = set()
    for count in range(excess+1):
        low_sets = ([(0,)+x for x in combinations(range(1, n), count-1)]
                    if count else [()])
        for low in low_sets:
            ordinary = [i for i in range(n) if i not in low]
            w = [1 if i in low else 2 for i in range(n)]

            def fill(j, left):
                if j == count:
                    for extra in combinations_with_replacement(ordinary, left):
                        v = w.copy()
                        for i in extra:
                            v[i] += 1
                        yield normalize(tuple(v))
                    return
                a, b = (low[j]-1) % n, (low[j]+1) % n
                deficit = max(0, 8-w[a]-w[b])
                if deficit > left:
                    return
                for u in range(deficit+1):
                    v = deficit-u
                    if (a in low and u) or (b in low and v):
                        continue
                    w[a] += u
                    w[b] += v
                    yield from fill(j+1, left-deficit)
                    w[a] -= u
                    w[b] -= v

            for key in fill(0, count+excess):
                if key not in seen:
                    assert sum(key) == 2*n+excess
                    seen.add(key)
                    if min(key[i-1]+4*s+key[(i+1) % n]
                           for i, s in enumerate(key)) >= 12:
                        yield key


def check_witness(word):
    """Direct vertex test, independent of packed bit masks and the state search."""
    labels = [tuple(frozenset({0: (), 1: (1,), 2: (2,), 3: (1, 2)}[int(x)])
                    for x in col) for col in word]
    assert all(len(c) == 6 for c in labels)
    for i, c in enumerate(labels):
        for r, label in enumerate(c):
            if not label:
                adjacent = [labels[i-1][r], labels[(i+1) % len(word)][r],
                            c[r-1], c[(r+1) % 6]]
                assert frozenset().union(*adjacent) == {1, 2}
    return sum(len(x) for c in labels for x in c)


def normal_windows():
    """Check all internally admissible normal windows of length eight."""
    states = list(product(COLUMNS[2], repeat=2))
    counts = {}
    for n in range(3, 9):
        states = [p+(z,) for p in states for z in extend(2, NEED[p[-1]] & ~p[-2])]
        counts[n] = len(states)
    assert all(p[:2] == p[-2:] for p in states)
    return counts


def local_check():
    """Test the short-window assertions in docs/local.md independently of n."""
    def shape(c):
        rows = [r for r, x in enumerate(unpack(c)) if x]
        if len(rows) == 1:
            return "D"
        d = rows[1]-rows[0]
        return "DABC"[min(d, 6-d)]

    def mate(c, d):
        left, right = unpack(c), unpack(d)
        return any(all((0, 2, 1, 3)[left[(r+j) % 6]] == right[r]
                       for r in range(6)) for j in (-1, 1))

    small, four = Counter(), Counter()
    for a, b in product(COLUMNS[2], repeat=2):
        for c in extend(2, NEED[b] & ~a):
            left, right = NEED[a] & ~b, NEED[c] & ~b
            if max(left.bit_count(), right.bit_count()) <= 3:
                pattern = "".join(map(shape, (a, b, c)))
                small[pattern] += 1
                if pattern == "CCC":
                    assert mate(a, b) and mate(b, c)
                else:
                    assert pattern == "BCB"
                    for end, outside in ((a, left), (c, right)):
                        assert outside.bit_count() == 3
                        assert 3 in unpack(NEED[outside] & ~end)
            for d in extend(2, NEED[c] & ~b):
                pattern = "".join(map(shape, (a, b, c, d)))
                four[pattern] += 1
                if pattern == "CCCC":
                    assert mate(a, b) and mate(b, c) and mate(c, d)
                else:
                    assert pattern == "DBBD"
                    assert min(left.bit_count(), (NEED[d] & ~c).bit_count()) >= 4
    return {"both_external_demands_at_most_three": small, "four_columns": four}


def run():
    if not __debug__:
        raise RuntimeError("Run without -O")
    result = {"normal_windows": normal_windows(), "local": local_check(), "experiments": {}}
    cycle = "020020 001001 200200 010010 002002 100100".split()
    for k in (1, 2, 3):
        n = 6*k+4
        exclusions = {}
        for excess in range(4):
            words = sorted(patterns(n, excess))
            for w in words:
                if possible(w):
                    raise AssertionError(("feasible unexpected weights", w))
            exclusions[excess] = {"infeasible_patterns": len(words),
                                  "including_a_one": sum(1 in w for w in words)}
        upper = ["330110"] + cycle*k + cycle[:3]
        assert len(upper) == n and check_witness(upper) == 2*n+4
        simple = ["111111"] + upper[:0:-1]
        assert len(simple) == n and check_witness(simple) == 2*n+4
        result["experiments"][n] = {"excluded": exclusions, "optimum": 2*n+4,
                                    "witness": upper, "simplified_witness": simple}
    return result


if __name__ == "__main__":
    output = json.dumps(run(), indent=2) + "\n"
    (Path(__file__).resolve().parents[1] / "results" / "exact-small.json").write_text(
        output, encoding="utf-8")
    print(output, end="")
