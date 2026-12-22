"""Check Wilson action Hessians at fixed SU(2) configurations by integer jets.

Use unit quaternions. A jet stores the value and first two derivatives of a
curve, without factorials. This checks only the deterministic plaquette bound.
"""
from itertools import combinations, product
from random import Random

rng = Random(141)
one = (1, 0, 0, 0)
zero = (0, 0, 0, 0)
units = [tuple(sign*int(i == j) for j in range(4))
         for i in range(4) for sign in (-1, 1)]


def mul(q, r):
    a, b, c, d = q
    e, f, g, h = r
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def add(*args):
    return tuple(map(sum, zip(*args)))


def inverse(jet):
    return tuple((a, -b, -c, -d) for a, b, c, d in jet)


def compose(left, right):
    a, b, c = left
    d, e, f = right
    return (mul(a, d), add(mul(b, d), mul(a, e)),
            add(mul(c, d), mul(b, e), mul(b, e), mul(a, f)))


def check(mode):
    side = 3
    sites = list(product(range(side), repeat=4))

    def step(x, i):
        return tuple((y+int(j == i)) % side for j, y in enumerate(x))

    jets = {}
    norm = 0
    for x in sites:
        for i in range(4):
            q = rng.choice(units) if mode == "mixed" else one
            v = zero
            if x[0] == 0 and i != 0:
                if mode == "single":
                    if x == (0, 0, 0, 0) and i == 1:
                        v = (0, 1, 0, 0)
                else:
                    v = (0, *(rng.randint(-3, 3) for _ in range(3)))
            norm += sum(k*k for k in v)
            jets[x, i] = q, mul(v, q), mul(v, mul(v, q))
    total = 0
    for x in sites:
        for i, j in combinations(range(4), 2):
            plaquette = (one, zero, zero)
            for jet in (jets[x, i], jets[step(x, i), j],
                        inverse(jets[step(x, j), i]), inverse(jets[x, j])):
                plaquette = compose(plaquette, jet)
            total -= plaquette[2][0]
    assert norm > 0 and abs(total) <= 18*norm
    if mode == "single":
        assert total == 6*norm
    print(mode, "action second derivative at beta=1", total, "squared norm", norm)


for case in ("single", "flat", "mixed"):
    check(case)
