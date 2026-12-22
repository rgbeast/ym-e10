"""Exact finite checks of the two cuts in sections 12 and 13, not a gauge simulation."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod


def check_updates(R, coords, rows, f, shifted, g, near, far):
    """Marginalize the exterior, then do exact conditional updates."""
    interior = [i for i in coords if i < R]
    index = [2*R-2, R] + interior
    weights = defaultdict(int)
    u, v, target = {}, {}, {}
    for x, mass in rows:
        key = tuple(x[i] for i in index)
        weights[key] += mass
        u[key], v[key], target[key] = f(x), shifted(x), g(x)
    total = sum(weights.values())

    def update(y, j):
        def flip(k):
            return k[:j] + (1-k[j],) + k[j+1:]
        return {k: (weights[k]*y[k]+weights[flip(k)]*y[flip(k)]) /
                (weights[k]+weights[flip(k)]) for k in weights}

    def norm2(y, z):
        return sum(weights[k]*(y[k]-z[k])**2 for k in weights) / total

    lost_u = lost_v = Q(0)
    start = norm2(u, v)
    for sweep in range(4):
        for j in range(2, len(index)):
            a, b = update(u, j), update(v, j)
            lost_u += norm2(u, a)
            lost_v += norm2(v, b)
            u, v = a, b
            assert lost_u + norm2(u, target) == near
            assert lost_v + norm2(v, target) == far
            residual = near-far-(lost_u-lost_v)
            assert -norm2(v, target) <= residual <= norm2(u, target)
            centered_sum = {k: u[k]+v[k]-2*target[k] for k in weights}
            assert residual**2 <= norm2(u, v)*norm2(centered_sum, dict.fromkeys(weights, Q(0)))
    assert norm2(u, v) < start
    print("  exact projection checks:", 4*len(interior), "steps, squared residual ratio",
          f"{float(norm2(u, v)/start):.6g}")


def check(R, source):
    # Two-state ring. Each original step has matrix B B^t.
    # Split only the remote steps needed by the two opposite cuts.
    B = ((3, 1), (1, 2))
    T = [[sum(B[i][z]*B[j][z] for z in range(2)) for j in range(2)]
         for i in range(2)]
    coords = sorted(set(range(0, 2*R, 2)) | {R, R-2})
    rows = []
    for bits in product((0, 1), repeat=len(coords)):
        x = dict(zip(coords, bits))
        weight = prod(B[x[u]][x[u+1]]*B[x[(u+2) % (2*R)]][x[u+1]]
                      if u+1 in x else T[x[u]][x[(u+2) % (2*R)]]
                      for u in range(0, 2*R, 2))
        rows.append((x, weight))
    Z = sum(w for x, w in rows)

    def value(x, j):
        return 3*x[(2*(source+j)) % (2*R)]-2

    def conditional(cuts, j=0):
        def key(x):
            return tuple(x[i % (2*R)] for i in cuts)
        masses = defaultdict(int)
        sums = defaultdict(int)
        for x, w in rows:
            masses[key(x)] += w
            sums[key(x)] += w*value(x, j)
        table = {k: Q(sums[k], m) for k, m in masses.items()}
        return lambda x: table[key(x)]

    def mean(fun):
        return Q(sum(w*fun(x) for x, w in rows), Z)

    f = conditional((0, R))
    fp = conditional((0, R), 1)
    shifted = conditional((-2, R-2))
    g = conditional((-2, R))
    c0, c1, c2 = [mean(lambda x: (3*x[-2*source % (2*R)]-2)*value(x, j))
                  for j in range(3)]
    assert mean(lambda x: f(x)**2) == c0
    assert mean(lambda x: f(x)*fp(x)) == c1
    assert mean(lambda x: fp(x)**2) == mean(lambda x: shifted(x)**2) == c2
    square = mean(lambda x: (f(x)-fp(x))**2)
    near = mean(lambda x: (f(x)-g(x))**2)
    far = mean(lambda x: (shifted(x)-g(x))**2)
    assert square == c0-2*c1+c2 > 0
    assert near-far == c0-c2
    assert near > 0 and far > 0
    print(f"R={R}, source={source}, near-far={near-far}, square={square}")
    check_updates(R, coords, rows, f, shifted, g, near, far)
    return near-far


for period in (8, 9):
    assert check(period, 1) > 0
    assert check(period, 2) < 0


# Each sum is a polynomial in p of degree at most 10. Eleven exact
# interpolation points check all three identities simultaneously.
for p in range(1, 12):
    values = [0, 0, 0]
    for n in range(p+1):
        h = prod(range(n+1, n+6))
        w = (p-n)*(p+1-n)
        b = 12*(p-n)-2*n
        for i, factor in enumerate((w*w, w*b, b*b)):
            values[i] += h*factor
    H = prod(range(p, p+8))
    assert 1260*values[0] == H*(p*p+7*p+7)
    assert 126*values[1] == H*(2*p+7)
    assert 2*values[2] == H
print("Three Laguerre sum identities verified by integer interpolation.")
