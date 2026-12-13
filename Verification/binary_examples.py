"""Exact cross-check using Gaussian integer amplitudes, no dependencies.

A displayed amplitude pair (x,y) denotes x+iy. States need not be divided
by their norm in the input. No operation on a floating point value is used.
The low-order bit defines the nontrivial additive character in these bases.
"""
from fractions import Fraction as F
from itertools import product

I4 = ((1, 0), (0, 1), (-1, 0), (0, -1))


def times(x, y):
    return x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0]


def conj(x):
    return x[0], -x[1]


def dot(signs, vector):
    return tuple(sum(s*y[j] for s, y in zip(signs, vector)) for j in (0, 1))


def norm(vector):
    return sum(x*x + y*y for x, y in vector)


def multiply(a, b, poly):
    value = 0
    top = 1 << (poly.bit_length()-1)
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        if a & top:
            a ^= poly
        b >>= 1
    return value


class Binary:
    def __init__(self, degree):
        self.q = q = 1 << degree
        poly = {2: 0b111, 3: 0b1011, 4: 0b10011}[degree]
        self.elements = X = range(q)
        self.m = m = [[multiply(a, b, poly) for b in X] for a in X]
        self.inv = [0] + [m[a].index(1) for a in X[1:]]
        self.signs = [[(-1)**(t & 1) for t in row] for row in m]
        self.active = [x for x in X if x & 1]
        # A quadratic refinement of the binary pairing (x,y) -> bit_0(t*x*y).
        basis = [1 << i for i in range(degree)]
        self.phase = []
        for t in X:
            def h(b, c):
                return m[t][m[b][c]] & 1
            row = []
            for x in X:
                bits = [b for b in basis if b & x]
                e = sum(h(b, b) for b in bits)
                e += 2*sum(h(b, c) for b in bits for c in bits if b < c)
                row.append(I4[e % 4])
            for x, y in product(X, repeat=2):
                assert row[x ^ y] == times(times(row[x], row[y]), (self.signs[t][m[x][y]], 0))
            self.phase.append(row)

    def coefficients(self, v):
        """Weyl coefficients, with no phase or normalization."""
        result = []
        for x in self.elements:
            band = [times(conj(v[i]), v[i ^ x]) for i in self.elements]
            result.append([dot(s, band) for s in self.signs])
        return result

    def rows(self, v):
        """Return Pauli biases as rational numbers, with the vertical row first."""
        w = norm(v)
        C = self.coefficients(v)
        rows = [[F(z[0], w) for z in C[0]]]
        for t in self.elements:
            r = [times(self.phase[t][x], C[x][self.m[t][x]]) for x in self.elements]
            assert all(b == 0 for a, b in r)
            rows.append([F(a, w) for a, b in r])
        assert all(row[0] == 1 for row in rows)
        assert sum(x*x for row in rows for x in row[1:]) == self.q-1
        return rows

    def charts(self, v):
        """Unnormalized amplitudes in each row basis."""
        yield v
        for phase in self.phase:
            z = [times(a, b) for a, b in zip(v, phase)]
            out = [dot(signs, z) for signs in self.signs]
            assert norm(out) == self.q * norm(v)
            yield out

    def tiles(self, v):
        C, W = self.coefficients(v), norm(v)
        m, X = self.m, self.elements
        for k in X[1:]:
            tile = {}
            for a in X:
                x = m[a][self.inv[k]]
                edge = [times(C[x][z], conj(C[x][z ^ k]))[1] for z in X]
                for b in X:
                    y = m[b][self.inv[k]]
                    num = sum(s*t for s, t in zip(self.signs[y], edge))
                    assert not num or (a & b & 1)
                    if a & b & 1:
                        tile[a, b] = F(num, 2*W*W)
            assert all(t == tile[b, a] for (a, b), t in tile.items())
            yield tile

    def verify(self, v):
        rows = self.rows(v)
        X = self.elements
        corrections, variances = [], []
        G = 0
        for row in rows:
            second = sum(t*t for t in row)
            third = sum(row[i]*row[j]*row[i ^ j] for i in X for j in X)
            variance = third-second**2
            g = sum(t*t*(1-t*t) for t in row)
            G += g
            variances.append(variance)
            corrections.append((variance-g)/2)
        T = sum(corrections)
        folded = plain = cert = 0
        for w in self.charts(v):
            for m in self.tiles(w):
                groups = [0]*self.q
                for (a, b), t in m.items():
                    groups[self.m[a][b]] += t
                    plain += t*t
                folded += sum(t*t for t in groups)
                if self.q == 4:
                    cert += m[1, 3]**2
                if self.q == 8:
                    for r, s in ((3, 5), (5, 7), (7, 3)):
                        cert += (m[r, r]+3*m[1, s])**2
        assert self.q**2 * sum(variances) == 8 * folded
        assert self.q**2 * G == 8 * plain
        if self.q == 4:
            assert 2*T == cert
        if self.q == 8:
            assert 24*(T+G/4) == cert
        print(f"q = {self.q:2}, W = {norm(v):4}, T = {T}, G = {G}, D_inf = {variances[0]}")
        return T, G, variances[0], corrections


def main():
    if not __debug__:
        raise SystemExit("Run Python without -O to enable exact checks.")
    for n in (2, 3, 4):
        Fq = Binary(n)
        v = [((i*i+1) % 5-2, (3*i+1) % 7-3) for i in Fq.elements]
        Fq.verify(v)
    F8 = Binary(3)
    v = [(0,2), (1,0), (1,-1), (1,1), (2,-2), (-2,2), (3,0), (0,0)]
    T,G,_,rows = F8.verify(v)
    assert T == F(-32304,83521) and G == F(27408,4913)
    assert [-83521*t for t in rows] == [7072,7716,1086,7716,1086,3366,448,3366,448]
    v = [(1,-5), (0,-1), (-1,5), (0,-1), (-5,2), (4,-4), (-5,-1), (1,0)]
    T,_,D,_ = F8.verify(v)
    assert T == F(-7929114,25411681) and D == F(1701120,25411681)
    assert 8*(T+7*D/2) < 0
    v = [(0,0),(3,4),(0,5),(-5,0),(-3,4),(0,-5),(-5,0),(3,-4),
         (-4,3),(4,3),(0,-5),(-3,-4),(-4,-3),(4,3),(4,-3),(5,0)]
    T,_,D,_ = Binary(4).verify(v)
    assert T == F(-402393328,2197265625) and D == 0
    print("Exact grouping, square identities and counterexamples checked.")


if __name__ == "__main__":
    main()
