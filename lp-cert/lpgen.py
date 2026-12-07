"""Exact replication of Algorithm 1 (arXiv:2601.19848 App. L) mirroring the Lean
definitions in QWE/LP/Constraints.lean. Rows are `a·x <= b` over x = A_0..A_n."""
from fractions import Fraction as F
from math import comb
import itertools, json, sys

def kraw(n, j, z):
    return sum((-1)**m * 3**(j-m) * comb(n-z, j-m) * comb(z, m) for m in range(j+1))

def nsub(a, b): return a - b if a >= b else 0   # Lean ℕ subtraction

def growthBound(n, k, w, y, M):
    r = nsub(nsub(n, k), y)
    return sum(comb(r, p) * comb(y, q) for p in range(r+1) for q in range(y+1)
               if p*nsub(w,1) + q*w <= M)

def std_rows(n, K, d):
    """StandardLP n K d as list of (tag, a, b), meaning a·x <= b."""
    rows = []
    N = n + 1
    c = F(K, 2**n)
    e = lambda i: [F(1) if j == i else F(0) for j in range(N)]
    rows.append(("a0_le", e(0), F(1)))
    rows.append(("a0_ge", [-v for v in e(0)], F(-1)))
    for i in range(N):
        rows.append((f"nonneg{i}", [-v for v in e(i)], F(0)))
    for i in range(N):
        mw = [c * kraw(n, i, j) for j in range(N)]
        diff = [mw[j] - e(i)[j] for j in range(N)]      # (c M A)_i - A_i
        if i < d:
            rows.append((f"macW_eq_le{i}", diff, F(0)))
            rows.append((f"macW_eq_ge{i}", [-v for v in diff], F(0)))
        else:
            rows.append((f"macW_ge{i}", [-v for v in diff], F(0)))  # A_i - cMA_i <= 0
    for i in range(N):
        sh = [F((-1)**j * kraw(n, i, j)) for j in range(N)]
        rows.append((f"shadow{i}", [-v for v in sh], F(0)))
    return rows

def weight_rows(n, k, d, w, y, parity, bS, bO):
    N = n + 1
    rows = std_rows(n, 2**k, d)
    ind = lambda p: [F(1) if p(j) else F(0) for j in range(N)]
    if w <= n:
        rows.append(("aw", [-v for v in ind(lambda j: j == w)], F(-y)))
    rows.append(("low", ind(lambda j: j < w), F(2**nsub(nsub(n,k),y))))
    for M in range(nsub(w,1), nsub(n,1)+1):
        rows.append((f"growth{M}", [-v for v in ind(lambda j: j <= M)], F(-growthBound(n,k,w,y,M))))
    pe = ind(lambda j: j % 2 == 0)
    rows.append(("parity_le", pe, F(2**nsub(nsub(n,k),parity))))
    rows.append(("parity_ge", [-v for v in pe], F(-2**nsub(nsub(n,k),parity))))
    if bS:
        rows.append(("single_le", ind(lambda j: j == 1), F(0)))
        rows.append(("single_ge", [-v for v in ind(lambda j: j == 1)], F(0)))
    if bO:
        rows.append(("overlap", [-v for v in ind(lambda j: 1 <= j <= min(2*w-2, n))], F(-(2*n-2*k-1))))
    return rows

# ---------- exact Farkas search: y>=0, y^T a = 0, y^T b = -1 (phase-1 simplex, Bland) ----------
def farkas(rows):
    m = len(rows); p = len(rows[0][1])
    # equations: for each var j: sum_i y_i a_ij = 0 ; sum_i y_i b_i = -1
    A = [[rows[i][1][j] for i in range(m)] for j in range(p)] + [[rows[i][2] for i in range(m)]]
    rhs = [F(0)]*p + [F(-1)]
    for r in range(len(A)):
        if rhs[r] < 0:
            A[r] = [-v for v in A[r]]; rhs[r] = -rhs[r]
    R = len(A)
    # tableau with artificials
    T = [A[r] + [F(1) if s == r else F(0) for s in range(R)] + [rhs[r]] for r in range(R)]
    basis = [m + r for r in range(R)]
    ncol = m + R
    # objective: minimise sum artificials
    def obj():
        z = [F(0)]*(ncol+1)
        for r in range(R):
            if basis[r] >= m:
                for c in range(ncol+1): z[c] += T[r][c]
        for c in range(m, m+R): z[c] -= 1 if False else 0
        return z
    while True:
        z = obj()
        # reduced cost for column c (minimising sum art): -z[c] for non-art, enter if z[c] > 0
        enter = next((c for c in range(m) if c not in basis and z[c] > 0), None)
        if enter is None: break
        ratios = [(T[r][-1] / T[r][enter], basis[r], r) for r in range(R) if T[r][enter] > 0]
        _, _, lr = min(ratios)
        piv = T[lr][enter]
        T[lr] = [v / piv for v in T[lr]]
        for r in range(R):
            if r != lr and T[r][enter] != 0:
                f = T[r][enter]
                T[r] = [a - f*b for a, b in zip(T[r], T[lr])]
        basis[lr] = enter
    if any(basis[r] >= m and T[r][-1] != 0 for r in range(R)):
        return None
    y = [F(0)]*m
    for r in range(R):
        if basis[r] < m: y[basis[r]] = T[r][-1]
    # verify exactly
    assert all(v >= 0 for v in y)
    assert all(sum(y[i]*rows[i][1][j] for i in range(m)) == 0 for j in range(p))
    assert sum(y[i]*rows[i][2] for i in range(m)) < 0
    return y

def admissible(n, k, w):
    for y in range(max(1, 2*n - nsub(w,1)*(n-k)), n-k+1):
        for par in (0, 1):
            if w % 2 == 1 and par == 0: continue
            if w % 2 == 0 and y == n-k and par == 1: continue
            yield y, par
