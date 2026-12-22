"""Exact diagnostics for the three-time criterion. Uses no Yang-Mills data."""
from fractions import Fraction as Q
from math import comb

def packet(n):
    # normalized measure (-log y) dy, p(y) = (y*(1-y))^n
    def moment(k):
        return sum(Q((-1)**j*comb(2*n,j), (2*n+j+k+1)**2) for j in range(2*n+1))
    mass = moment(0)
    assert mass > 0
    return (moment(1)-moment(2))/mass

def thermal():
    # L=diag(1,1/2), B=[[1,1],[2,1]], R=12, w=2, d=t=1.
    lam = [Q(1), Q(1,2)]
    b = [[1,1],[2,1]]
    z = sum(x**12 for x in lam)
    def k(n):
        return sum(lam[i]**(8-n)*lam[j]**n*b[i][j]**2/z
                   for i in range(2) for j in range(2))
    atoms = [(lam[j]/lam[i],lam[i]**8*b[i][j]**2/z)
             for i in range(2) for j in range(2)]
    assert any(y > 1 and weight > 0 for y, weight in atoms)
    for n in range(8):
        assert k(n) == sum(weight*y**n for y,weight in atoms)
    deficit = k(0)/4-k(1)+k(2)
    assert deficit == sum(weight*(y-Q(1,2))**2 for y,weight in atoms)
    print('Two levels, ratios including 2, exact deficit:',deficit)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    thermal()
    for n in (0,1,4,16,64,256):
        j=packet(n)
        assert 0 < j < Q(1,4)
        if n==256:
            assert j > Q(2497,10000)
        print('n =',n,'  quotient (rounded):',format(float(j),'.9f'))
