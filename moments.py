"""Exact scalar moment obstruction. No Wilson data are used."""
from fractions import Fraction as Q
from math import comb, prod


def mul(p, q):
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def tail(n):
    # Sum over k>=1 of 2^(-k) (1 - 2^(-k))^n.
    return sum(Q((-1)**j * comb(n, j), 2**(j+1)-1) for j in range(n+1))


def pair(p, moments):
    return sum(v*moments(i) for i, v in enumerate(p))


def example(d):
    a = Q(1, 2)
    nodes = [Q(i, 2*(d+2)) for i in range(1, d+2)]
    base = Q(1, d+1)
    c = []
    for x in nodes:
        p = [Q(1)]
        for y in nodes:
            if y != x:
                p = mul(p, [-y, Q(1)])
        c.append(pair(p, tail) / prod(x-y for y in nodes if y != x))
    eps = base/(2*max(map(abs, c)))
    w = [base-eps*t for t in c]
    assert eps > 0 and min(w) >= base/2
    def good(n):
        return base*sum(x**n for x in nodes)
    def bad(n):
        return sum(v*x**n for v, x in zip(w, nodes)) + eps*tail(n)
    assert good(0) == bad(0) == 1
    assert all(good(n) == bad(n) for n in range(d+1))
    assert bad(d+1) > good(d+1)
    # Include the squared time difference from the mixed quotient.
    p = [Q(1), Q(-1)]
    for x in nodes:
        p = mul(p, [-x, Q(1)])
    form = mul(mul(p, p), [a, Q(-1)])
    assert pair(form, good) == 0 and pair(form, bad) < 0
    print(f'd={d}: moments 0..{d} identical, eps={eps}, separating form negative: PASS')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    for d in [0, 1, 3, 7, 15]:
        example(d)
