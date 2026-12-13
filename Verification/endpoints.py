"""Recompute the endpoint calculations over the field of rational functions.

Pairs of univariate polynomials are deliberately left unreduced. Equality is
tested by cross multiplication in Z[q]. No computer algebra system is needed.
"""
from itertools import zip_longest


def add(a, b):
    return tuple(x+y for x, y in zip_longest(a, b, fillvalue=0))


def mul(a, b):
    out = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i+j] += x*y
    return tuple(out)


def rf(x):
    if isinstance(x, Rat):
        return x
    if not isinstance(x, int):
        raise TypeError(x)
    return Rat((x,))


class Rat:
    """Ascending coefficients for numerator and denominator."""
    def __init__(self, num, den=(1,)):
        assert any(den)
        self.n, self.d = num, den

    def __add__(self, x):
        y = rf(x)
        return Rat(add(mul(self.n, y.d), mul(y.n, self.d)), mul(self.d, y.d))

    __radd__ = __add__

    def __neg__(self):
        return Rat(tuple(-a for a in self.n), self.d)

    def __sub__(self, x):
        return self + (-rf(x))

    def __rsub__(self, x):
        return rf(x) + (-self)

    def __mul__(self, x):
        y = rf(x)
        return Rat(mul(self.n, y.n), mul(self.d, y.d))

    __rmul__ = __mul__

    def __truediv__(self, x):
        y = rf(x)
        return self*Rat(y.d, y.n)

    def __rtruediv__(self, x):
        return rf(x)/self

    def __pow__(self, e):
        assert isinstance(e, int) and e >= 0
        z = rf(1)
        for _ in range(e):
            z = z*self
        return z

    def __eq__(self, other):
        return not any((self-rf(other)).n)


q = Rat((0, 1))
N, M = q-1, q+1


def horner(coeffs, start):
    value = 0
    for c in coeffs:
        value = value*start+c
        # Positive partial evaluations imply positivity on the whole ray.
        assert value > 0
    return Rat(tuple(reversed(coeffs)))


def check_sign(e):
    A = q*(3*q**3-19*q**2+28*q-2+2*e*N)/(2*N**4)
    C = q*q*(q-2)/(2*M**3)
    b = -(2*q*q-13*q+1-2*e*N)/N**2
    d = -(2*q-1)/M
    E = q*q-(2+e)*q-2
    Z = q*E+N+e*b*(-e*q-2)+q*d+(q/2-1)*b*b+q*d*d/2

    def J(m, a, z):
        return 2*m**4/q**2*(m*z-a*a)

    if e == -1:
        gap = Z-J(N, A, A*A/6)-J(M, C, C*C/2)
        assert 6*N**3*M*gap == q*q*(q-2)*horner([75,-362,329,658], 8)
        print("Odd-degree gap checked over Z[q] and positive for q >= 8.")
        return

    def delta(x):
        return Z-J(N, A, x*x/2+(A-x)**2/6)-J(M, C, C*C/4)

    r = rf(6)/7+8/q
    assert delta(rf(0))*24*N**3*M == horner(
        [3,231,-1943,4633,-1696,-5596,1696,-128], 1024)
    assert delta(r)*1176*q**4*N**3*M == horner(
        [3,-2121,-124631,780969,-1890896,2334500,-1278704,-1184928,
         2518208,-1870208,680960,-100352], 1024)
    Y1 = q-b+2*N**2*A/q
    assert Y1 == (4*q**2-15*q+1)/N
    P = N/3*(q-b+2*N**2*r/q)-Y1
    assert P == (2*N**4*r+q**4-12*q**3+31*q**2)/(3*q*N)
    assert (P-47*q*q/52)*1092*q*q*N == horner(
        [1,-53,-8268,32448,-22672,5824], 1024)
    bound = 4/q*(J(M,C,C*C/4)-q*d-q*d*d/2)-2
    assert bound == (q-4)*(q-2)**2/(2*(q+1))
    assert 2*(q+1)*(E/2-bound) == horner([6,-25,14], 1024)
    assert 26*(rf(47)/52)/9-rf(1)/9-2 == rf(1)/2
    print("Even-degree gaps, cube mass and involution bounds verified for q >= 1024.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    check_sign(-1)
    check_sign(1)
