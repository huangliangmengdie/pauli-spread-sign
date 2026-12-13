"""Independent finite sums for the two character families, using integers.

Enumerate products directly before using any of the one-variable reductions.
The two groups are indexed by field labels, with q denoting infinity. At q=64
there are 262144 ordered triples in the larger enumeration.
"""
from fractions import Fraction as R
from itertools import product

from binary_examples import multiply


def verify(n):
    q = 1 << n
    poly = {2: 7, 3: 11, 4: 19, 5: 37, 6: 67}[n]
    K = range(q)
    nonzero, punctured = K[1:], K[2:]
    m = [[multiply(i, j, poly) for j in K] for i in K]
    inv = [0] + [m[i].index(1) for i in nonzero]
    sq = [m[x][x] for x in K]

    def character(x):
        t = 0
        for _ in range(n):
            t ^= x
            x = sq[x]
        assert t in (0, 1)
        return 1-2*t

    c = [character(x) for x in K]
    nu, eps = c.index(-1), c[1]
    assert sum(c) == 0 and eps == (-1)**n
    Q = [sq[x] ^ x ^ nu for x in K]
    assert 0 not in Q

    def group(u, v):
        if max(u, v) == q:
            return min(u, v)
        den = u ^ v ^ 1
        return m[m[u][v] ^ nu][inv[den]] if den else q

    # Verify group law and evaluate the two triple sums directly.
    U = range(q+1)
    t = [[group(u, v) for v in U] for u in U]
    for u, v, w in product(U, repeat=3):
        assert t[t[u][v]][w] == t[u][t[v][w]]
    phi = [x ^ 1 for x in inv]
    s, uvals = [0]*q, [0]*(q+1)
    for u, v, w in product(K, repeat=3):
        sign = c[m[u][v] ^ m[v][w] ^ m[w][u] ^ u ^ v ^ w ^ 1]
        uvals[t[t[u][v]][w]] += sign
        if min(u, v, w) >= 2:
            s[m[m[phi[u]][phi[v]]][phi[w]]] += sign
    assert s[1] == (q-2)*(q-3) and sum(s) == q*q-6-2*eps
    assert uvals[q] == -q*(q-1) and sum(uvals) == q*q

    klo = [sum(c[x ^ m[a][inv[x]]] for x in nonzero) for a in K]
    B = [c[k]*klo[m[sq[k]][sq[k] ^ k]] for k in K]
    X = []
    for h in K:
        # M(h) in the paper. Both summation variables are nonzero.
        total = sum(c[x ^ m[h][inv[x]] ^ y ^ m[sq[h]][inv[m[x][y]]]]
                    for x, y in product(nonzero, repeat=2))
        X.append(total-q)
        if h:
            L = sum(c[m[h][r] ^ inv[r] ^ y ^ m[m[h][r ^ inv[r]]][inv[y]]]
                    for r, y in product(nonzero, repeat=2))
            W = 0
            for z in nonzero:
                b = 1 ^ z ^ m[h][inv[z]]
                W += c[b]*klo[m[m[z][b]][sq[b]]]
            assert W == eps*L-q
            assert L-total == q*(eps*c[h]+eps-1)
    for k in punctured:
        h = k ^ sq[k]
        assert B[k]**2 == B[k ^ 1]**2 == X[h]+q
        assert s[phi[k]] == 6+eps*X[h]
    for k in K:
        assert uvals[k] == 2*q-eps*X[Q[k]]
    for w in K:
        coeff = -1 if not w else B[inv[w]]-1
        assert sum(c[m[w][h]]*X[h] for h in K) == q*coeff
    E = q*q-(2+eps)*q-2
    assert sum(B[k]**2 for k in punctured) == E
    assert sum(X[h]**2 for h in nonzero) == q*E+q-1
    assert 2*sum(X[h] for h in nonzero if c[h] == 1) == -eps*q-2
    assert 2*sum(X[h] for h in K if c[h] == -1) == eps*q
    D = sum((B[k]-B[m[k][inv[1 ^ k]]])**2 for k in punctured)
    assert 4*sum(X[h]**2 for h in K if c[h] == -1) == q*(D+2)

    # Obtain the inverse transforms in two separate ways.
    N, M = q-1, q+1
    A = R(q*(3*q**3-19*q*q+28*q-2+2*eps*N), 2*N**4)
    C = R(q*q*(q-2), 2*M**3)
    b, d = R(-(2*q*q-13*q+1-2*eps*N), N**2), R(-(2*q-1), M)
    Ls = R(-q*(q**3-9*q*q+19*q-1), N**3)
    Lu = R(-q*(q*q+1), M**2)
    fs = [Ls*(R(i == 1)-R(1, N)) + R(q, N*N)*(s[i]-R(sum(s), N)) for i in K]
    fu = [Lu*(R(i == q)-R(1, M)) - R(q, M*M)*(uvals[i]-R(sum(uvals), M)) for i in U]
    assert fs[1] == 2*A and fu[q] == 2*C
    for k in punctured:
        assert fs[phi[k]] == R(q, N*N)*(eps*X[sq[k] ^ k]+b)
    for k in K:
        assert fu[k] == R(q, M*M)*(eps*X[Q[k]]+d)
    assert all(fs[i] == fs[sq[i]] == fs[inv[i]] for i in nonzero)
    assert all(fu[i] == fu[t[i][i]] == fu[i ^ 1] for i in K)
    print(f"q={q:2d}, trace sign={eps:+d}, joint energy={q*E+q-1}, difference energy={D}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    for n in range(2, 7):
        verify(n)
    print("All direct triple sums, transforms and joint energy identities agree.")
