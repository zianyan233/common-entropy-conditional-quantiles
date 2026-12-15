"""Exact finite sanity checks for the common-entropy triangle argument.
No simulation, floating point, or inference from finite grids to continuous laws.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, prod

def simplex_moment_integral(n,h):
    # E[U^h] = h times integral_0^1 x^(h-1) (1-x)^(n-1) dx.
    return sum(F(h*(-1)**j*comb(n-1,j),h+j) for j in range(n))

for n in range(2,100):
    assert simplex_moment_integral(n,1) == F(1,n)
    assert simplex_moment_integral(n,2) == F(2,n*(n+1))
    assert (n*n*simplex_moment_integral(n,2))**2 < 4

for i in range(1,129):
    delta = F(i,128)
    u=delta/4
    den=1-u*(1-delta)
    num=1-u+2*u**2
    assert 0<num<den<=1
    assert den-num==delta**2/8
    assert num/den<=1-delta**2/8
    for x in (F(0),u,1/u,2*u,3*u,10*u):
        assert (1-x+x*x/2)*(1+x+x*x/2) == 1+x**4/4
for q in range(2,100):
    assert F(q-1,q)**q<=F(1,2)

for t in range(5,101):
    for logN,logk,ell in [(2**t,6*t,2*t),(4*t,4*t,t)]:
        d=F(1,2**ell)
        q=8/d**2
        blocks=2**logk/q
        assert q.denominator==1 and blocks ==2**(2*t-3)
        assert 2*logN-blocks<=-2*logN
        assert d*(ell+2+logN) < (1-d)*logN
        if logN==2**t:
            assert logk < logN

def test_table(p,d):
    n=len(p)
    core=(1-d)/(n*n)
    assert sum(map(sum,p)) == 1 and min(map(min,p))>=core
    atoms=[[[core for _ in range(n)] for _ in range(n)]]
    atoms.extend([[(p[i][j]-core if i==r else F(0)) for j in range(n)]
                  for i in range(n)] for r in range(n))
    assert sum(map(sum,atoms[0]))==1-d
    assert sum(sum(map(sum,a)) for a in atoms[1:])==d
    for i,j in product(range(n),repeat=2):
        assert sum(a[i][j] for a in atoms)==p[i][j]
        assert sum(p[i])>=(1-d)/n
        assert sum(row[j] for row in p)>=(1-d)/n
    for a in atoms:
        mass=sum(map(sum,a))
        assert min(map(min,a))>=0
        for i,j in product(range(n),repeat=2):
            # Conditional independence using unnormalized tables, including zero atoms.
            assert mass*a[i][j]==sum(a[i])*sum(row[j] for row in a)

cases=0
for m in (2,3,4,5):
    grid=[(F(i,m),F(m-i,m)) for i in range(m+1)]
    worlds=[[[a[i]*(b if i==0 else c)[j] for j in range(2)] for i in range(2)]
            for a,b,c in product(grid,repeat=3)]
    for A,B in product(worlds,repeat=2):
        P=[[(A[i][j]+B[i][j])/2 for j in range(2)] for i in range(2)]
        test_table(P,1-4*min(map(min,P)))
        cases+=1
print('PASS exact simplex moment n=2..99, 128 tilts, 192 dyadic certificates,',cases,'triangle tables')
