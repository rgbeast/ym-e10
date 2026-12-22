"""Numerical diagnostics for section 11. Requires mpmath. No Wilson data."""
from functools import lru_cache
import mpmath as mp

mp.mp.dps = 50


@lru_cache(None)
def shell(t, m, spin=2):
    # E=m+x^2 removes the threshold singularity.
    def integrand(x):
        E = m + x*x
        radial = x**3 * (2*m + x*x)**mp.mpf("1.5")
        polynomial = E**2 + (3*m*m/2 if spin == 2 else 0)
        return 2*x * mp.exp(-t*E) * radial * polynomial
    return mp.quad(integrand, [0, 1, 2, mp.inf])


def column(m):
    return mp.matrix([shell(t, m) for t in (2, 3, 4)])


for t in (2, 3, 4):
    assert mp.almosteq(shell(t, 0), mp.mpf(120)/t**6)
    previous = (mp.mpf(t)/(t+1))**6
    for m in (mp.mpf("0.5"), 1, 2):
        ratio = shell(t+1, m)/shell(t, m)
        scalar = shell(t+1, m, 0)/shell(t, m, 0)
        assert 0 < scalar < ratio < previous
        previous = ratio

V = mp.matrix([list(column(m)) for m in (1, 2, 3)]).T
base = mp.ones(3, 1)
reference = V*base
print("F(2), F(3), F(4) =", mp.nstr(list(reference), 12))
for depth in (1, 4, 12):
    tail = mp.zeros(3, 1)
    for j in range(1, depth+1):
        m = mp.mpf(2)**(-j)
        tail += m*column(m)
    x = mp.lu_solve(V, tail)
    eps = 1/(2+2*mp.norm(x, mp.inf))
    weights = base-eps*x
    residual = mp.norm(V*weights+eps*tail-reference, mp.inf)
    assert min(weights) > mp.mpf("0.5") and residual < mp.mpf("1e-45")
    print("depth", depth, "edge", mp.nstr(m, 10), "weights",
          mp.nstr(list(weights), 12), "residual < 1e-45")
print("Finite tails only. The infinite tail is treated in the proof.")
