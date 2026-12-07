"""Mirror of QWE/LP/Certificate.lean `stdRows` / `weightRows` (integer rows, same order),
plus exact Farkas certificates scaled to natural-number multipliers."""
from fractions import Fraction as F
from math import comb, lcm
from lpgen import kraw, nsub, growthBound, farkas

def unit(n, i): return [1 if j == i else 0 for j in range(n+1)]
TRIV = lambda n: ([0]*(n+1), 0)

def stdRows(n, k, d):
    N = n+1; R = []
    R.append((unit(n,0), 1)); R.append(([-v for v in unit(n,0)], -1))
    for i in range(N): R.append(([-v for v in unit(n,i)], 0))
    for i in range(N): R.append(([2**n*unit(n,i)[j] - 2**k*kraw(n,i,j) for j in range(N)], 0))
    for i in range(N):
        R.append(([2**k*kraw(n,i,j) - 2**n*unit(n,i)[j] for j in range(N)], 0) if i < d else TRIV(n))
    for i in range(N): R.append(([-((-1)**j * kraw(n,i,j)) for j in range(N)], 0))
    return R

def weightRows(n, k, d, w, y, par):
    N = n+1; R = stdRows(n, k, d)
    for i in range(N): R.append(([-v for v in unit(n,i)], -y) if i == w else TRIV(n))
    R.append(([1 if j < w else 0 for j in range(N)], 2**nsub(nsub(n,k),y)))
    for M in range(n):
        R.append(([-(1 if j <= M else 0) for j in range(N)], -growthBound(n,k,w,y,M)) if nsub(w,1) <= M else TRIV(n))
    ev = [1 if j % 2 == 0 else 0 for j in range(N)]
    R.append((ev, 2**nsub(nsub(n,k),par))); R.append(([-v for v in ev], -2**nsub(nsub(n,k),par)))
    return R

def cert(rows):
    y = farkas([("", [F(v) for v in a], F(b)) for a, b in rows])
    if y is None: return None
    L = 1
    for v in y: L = lcm(L, v.denominator)
    c = [(i, int(v*L)) for i, v in enumerate(y) if v != 0]
    g = 0
    from math import gcd
    for _, m in c: g = gcd(g, m)
    c = [(i, m//g) for i, m in c]
    # independent integer re-check
    N = len(rows[0][0])
    assert all(sum(m*rows[i][0][j] for i, m in c) == 0 for j in range(N))
    assert sum(m*rows[i][1] for i, m in c) < 0
    return c
