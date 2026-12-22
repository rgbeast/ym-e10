"""Exact train diagnostic with a probability-zero selected phase.
Sympy polynomials over the rationals. No simulation or Yang-Mills gap input.
"""
import sympy as sp

y = sp.Symbol("y")
q = sp.Rational
b = q(3, 8)


def poly(x):
    return sp.Poly(x, y, domain=sp.QQ)


one, zero, u = map(poly, (1, 0, y))


def average(p):
    # Uniform phase law on [0, 1/2].
    return sum(c / (2**k * (k+1)) for (k,), c in p.terms())


def word(v, times, length):
    # In the basis of constants and the mean-zero spin, the two-state
    # reversible step is diag(1,y). X is multiplication by y + spin.
    # The two spin values obey spin^2=1+spin, with mean zero.
    a, d = v
    last = length
    for t in reversed(times):
        assert 0 <= t <= last
        d *= u**(last-t)
        a, d = u*a+d, a+(one+u)*d
        last = t
    return a, d*u**last


def gate(v):
    # The block occupies coordinates -2 through 3 relative to its center.
    # Shift them by two to represent a length-five transfer.
    a, d = word(v, (), 5)
    # A zero-mean addition keeps the same phase reading and makes the
    # finite-spacing correction nontrivial.
    for t, sign in ((2, 1), (3, -1)):
        c, e = word(v, (t,), 5)
        a += sign*c
        d += sign*e
    for left, sign in ((1, 1), (0, -1)):
        for right, coeff in ((3, -b), (4, 1+b), (5, -1)):
            c, e = word(v, (left, right), 5)
            a += 32*sign*coeff*c
            d += 32*sign*coeff*e
    return a, d


def mixed_reading(L):
    assert L >= 6
    a, d = gate((one, zero))
    a, d = gate((a, d*u**(L-5)))
    a, d = word((a, d), (1,), L-2)
    # Subtract the time-one translate of the whole ket.
    d = (one-u)*d
    return average((u-b)*d*d)


f = u**2*(one-u)**2*(u-b)
assert f.eval(q(1, 2)) == q(1, 128)
assert average(f) == -q(1, 960)
assert gate((one, zero))[0] == one+32*f
target = average(f*(one+32*f)**4)
assert target == q(232022741, 421748490240)
print("Mixed plateau for X:", average(u*u)-average(u)**2)
print("Initial mixed signed form:", average(f))
print("Selected signed form:", f.eval(q(1, 2)))
print("Two-gate train limit:", target)
for L in (6, 10, 20, 40):
    observed = mixed_reading(L)
    print("L =", L, "signed form %.12g, absolute error %.4g" %
          (float(observed), float(abs(observed-target))))
assert observed > 0 and abs(observed-target) < q(1, 10**12)
print("sympy", sp.__version__)
