"""Exact transfer checks for section 14, using rational two- and three-level data."""
from fractions import Fraction as Q
from itertools import product


def check(r, b, eigen, B):
    pairs = list(product(range(len(eigen)), repeat=2))
    assert all(B[i][j] == B[j][i] for i, j in pairs)
    Z = sum(x**r for x in eigen)
    G = {s: sum(B[i][j]**2 * eigen[i]**(r-s-2*b)*eigen[j]**(s-2*b)
                for i, j in pairs)/Z for s in range(2*b+1, r-2*b)}
    assert all(G[s] == G[r-s] for s in G)
    D = {}
    for j in range(min(G), max(G)-1):
        D[j] = G[j]-2*G[j+1]+G[j+2]
        square = sum((B[i][l]*(eigen[i]-eigen[l]))**2 * eigen[i]**(r-j-2*b-2)
                     * eigen[l]**(j-2*b) for i, l in pairs)/Z
        assert D[j] == square >= 0
    for s in range(min(G), (r-2)//2 + 1):
        assert G[s]-G[s+2] == sum(D[j] for j in range(s, r-s-2))
    curve = [D[s-1]/G[s] for s in range(min(G)+1, r//2+1)]
    assert all(a >= c >= 0 for a, c in zip(curve, curve[1:]))
    return len(D), len(curve)


for r in (18, 19, 40, 41):
    for b in (0, 2):
        print("period", r, "radius", b, "squares and curvature counts",
              check(r, b, [Q(1), Q(3, 4), Q(1, 3)],
                    [[1, -3, 1], [-3, 0, 2], [1, 2, 4]]))

# Midpoint example at a fixed lattice step log(2), without the step prefactor.
for r in (16, 32, 64, 128):
    y = Q(1, 2)
    def g(s):
        return y**s + y**(r-s) + y**(r//4)
    def ratio(s):
        return (g(s-1)-2*g(s)+g(s+1))/g(s)
    assert ratio(2) > ratio(r//2) > 0
    print("period", r, "fixed", float(ratio(2)), "midpoint", float(ratio(r//2)))
