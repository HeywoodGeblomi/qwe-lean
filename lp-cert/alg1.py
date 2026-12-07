from lpgen import *
INF = 10**9
TABLE1 = {
 (4,1,2):3,(4,2,2):4,
 (5,1,2):3,(5,2,2):4,(5,1,3):4,(5,2,3):INF,
 (6,1,2):3,(6,2,2):4,(6,3,2):4,(6,4,2):6,(6,1,3):4,(6,2,3):INF,(6,3,3):INF,(6,4,3):INF,
 (7,1,2):3,(7,2,2):4,(7,3,2):4,(7,4,2):6,(7,1,3):4,(7,2,3):INF,(7,3,3):INF,(7,4,3):INF,
 (8,1,2):3,(8,2,2):3,(8,3,2):4,(8,4,2):4,(8,5,2):6,(8,6,2):8,(8,1,3):4,(8,2,3):4,(8,3,3):6,(8,4,3):INF,(8,5,3):INF,(8,6,3):INF,
 (9,1,2):3,(9,2,2):3,(9,3,2):4,(9,4,2):4,(9,5,2):5,(9,6,2):7,(9,1,3):4,(9,2,3):4,(9,3,3):5,(9,4,3):INF,(9,5,3):INF,(9,6,3):INF,
}
def run(N, use_overlap, n_start=1):
    WLB = {}; log = {}
    def W(n,k,d): return WLB.get((n,k,d), INF if n < n_start else None)
    for n in range(n_start, N+1):
        for d in range(2, n+1):
            for k in range(1, n+1):
                if d == 2 and 4*k <= n:
                    WLB[(n,k,d)] = 3; log[(n,k,d)] = "thm12"; continue
                if farkas(std_rows(n, 2**k, d)) is not None:
                    WLB[(n,k,d)] = INF; log[(n,k,d)] = "std_infeasible"; continue
                ws = max(4, -(-2*n // (n-k))) if k < n else n+1
                res = INF; used = []
                for w in range(ws, n+1):
                    prev = WLB.get((n-1,k,d), INF)
                    bS = w < prev
                    r = max([F(k2,n2) for (n2,k2,d2),v in WLB.items() if n2 <= n-1 and d2 >= d and v <= w and k2 >= 1] + [F(0)])
                    bO = use_overlap and r < F(k, n)
                    feas = False
                    for y, par in admissible(n, k, w):
                        if farkas(weight_rows(n,k,d,w,y,par,bS,bO)) is None:
                            feas = True; break
                    if feas: res = w; break
                    used.append((w, bS, bO))
                WLB[(n,k,d)] = res; log[(n,k,d)] = used
    return WLB, log
if __name__ == "__main__":
    for mode in (True, False):
        WLB, log = run(9, mode)
        print("=== overlap" if mode else "=== NO overlap")
        for key, v in sorted(TABLE1.items()):
            got = WLB[key]
            flag = "" if got == v else "  <-- MISMATCH"
            print(key, "table", "inf" if v==INF else v, "got", "inf" if got==INF else got, log[key], flag)
        extra = [(k, v) for k, v in sorted(WLB.items()) if k[0] >= 4 and k not in TABLE1 and v < INF and k[2] <= k[0]]
        print("finite entries not in Table1:", extra)
