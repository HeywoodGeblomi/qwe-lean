"""Appendix J constructions (arXiv:2601.19848) for the 33 finite Table 1 entries (n ≤ 9),
written out as explicit generator lists. `A ⊗ [[m,0]]` appends m qubits, each fixed by a
single-qubit Z; `A ⊗ B` is the disjoint union of generator sets. Each code is checked
(commutation, independence, k, exact distance, maximal generator weight) and a
weight-d logical witness is found."""
from itertools import combinations, product
import sys
sys.path.insert(0, "../lp-cert")
from alg1 import TABLE1, INF

C412 = ["XXXI", "IYYY", "ZIZZ"]
C422 = ["XXXX", "ZZZZ"]
C513 = ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]
C632 = ["XXXXII", "IIYYYY", "ZZIIZZ"]
C642 = ["XXXXXX", "ZZZZZZ"]
C823 = ["ZIIIIYZY", "IIIZXIXZ", "ZZIYYIII", "IZXIIXIZ", "IXZIZIZI", "XIZZIZII"]

def tensor(*codes):
    ns = [len(c[0]) if c else 0 for c in codes]
    out = []
    for idx, c in enumerate(codes):
        pre = "I" * sum(ns[:idx]); post = "I" * sum(ns[idx+1:])
        out += [pre + g + post for g in c]
    return out
def pad(m):  # [[m,0]]
    return [("I"*i + "Z" + "I"*(m-1-i)) for i in range(m)] or [""]
def tp(code, m):
    if m == 0: return list(code)
    n = len(code[0])
    return [g + "I"*m for g in code] + ["I"*n + p for p in pad(m)]

CODES = {
 (4,1,2): C412, (4,2,2): C422,
 (5,1,2): tp(C412,1), (5,2,2): tp(C422,1), (5,1,3): C513,
 (6,1,2): tp(C412,2), (6,2,2): tp(C422,2), (6,3,2): C632, (6,4,2): C642, (6,1,3): tp(C513,1),
 (7,1,2): tp(C412,3), (7,2,2): tp(C422,3), (7,3,2): tp(C632,1), (7,4,2): tp(C642,1), (7,1,3): tp(C513,2),
 (8,1,2): tp(C412,4), (8,2,2): tensor(C412,C412), (8,3,2): tp(C632,2), (8,4,2): tensor(C422,C422),
 (8,5,2): ["XXXXXXII","IIYYYYYY","ZZIIZZZZ"], (8,6,2): ["XXXXXXXX","ZZZZZZZZ"],
 (8,1,3): tp(C513,3), (8,2,3): C823, (8,3,3): ["XIZIYZXY","ZIZXIYYX","IXZZYXYI","IZIYZXXY","IIXYXZYZ"],
 (9,1,2): tp(C412,5), (9,2,2): tp(tensor(C412,C412),1), (9,3,2): tp(C632,3), (9,4,2): tp(tensor(C422,C422),1),
 (9,5,2): ["IIIIXXXXX","IIZZXYYII","ZZIXZIIIZ","YYXIZIIZI"], (9,6,2): ["IIIXXXXXX","XXXIIZZZZ","ZZZZZIIZY"],
 (9,1,3): tp(C513,4), (9,2,3): tp(C823,1),
 (9,3,3): ["IIIIXXXXX","IXIZYIZXI","IYYIIXIZY","XZXIXXIII","YIIZIYIXY","ZIYYIIYIY"],
}

def vec(p):  # symplectic (x|z) as int bitmasks
    x = z = 0
    for i, c in enumerate(p):
        if c in "XY": x |= 1 << i
        if c in "ZY": z |= 1 << i
    return x, z
def sip(a, b):
    return (bin(a[0] & b[1]).count("1") + bin(a[1] & b[0]).count("1")) % 2
def rank(vs, n):
    rows = [v[0] | (v[1] << n) for v in vs]; r = 0
    for bit in range(2*n):
        piv = next((i for i in range(r, len(rows)) if rows[i] >> bit & 1), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i] >> bit & 1: rows[i] ^= rows[r]
        r += 1
    return r
def wt(p): return sum(c != "I" for c in p)
def check(key, gens):
    n, k, d = key
    vs = [vec(g) for g in gens]
    assert all(len(g) == n for g in gens), key
    assert all(sip(a, b) == 0 for a in vs for b in vs), key
    assert rank(vs, n) == len(gens) == n - k, (key, rank(vs, n), len(gens))
    r0 = rank(vs, n)
    def logical(p):
        v = vec(p)
        return all(sip(v, s) == 0 for s in vs) and rank(vs + [v], n) > r0
    wit = None
    for w in range(1, d+1):
        for supp in combinations(range(n), w):
            for ps in product("XYZ", repeat=w):
                p = ["I"]*n
                for q, c in zip(supp, ps): p[q] = c
                p = "".join(p)
                if logical(p):
                    assert w == d, (key, "logical of weight", w, p)
                    wit = wit or p
        if w == d: assert wit, (key, "no logical of weight d")
    maxw = max(wt(g) for g in gens)
    assert maxw == TABLE1[key], (key, maxw, TABLE1[key])
    return wit

if __name__ == "__main__":
    fin = {t: w for t, w in TABLE1.items() if w < INF}
    assert set(fin) == set(CODES), set(fin) ^ set(CODES)
    for key in sorted(CODES):
        print(key, fin[key], check(key, CODES[key]))
