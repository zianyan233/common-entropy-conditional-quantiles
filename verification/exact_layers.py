"""Exact finite checks for layered quantile packing, negative association
on a simplex grid, and downward rounding of product mixtures. Not a proof
of the probabilistic asymptotics."""
from fractions import Fraction as F
from itertools import product
from math import prod

def tables(m,n):
    for flat in product((1,3,9),repeat=m*n):
        total=sum(flat)
        yield [[F(flat[i*n+j],total) for j in range(n)] for i in range(m)]

def verify_packing(p):
    m,n=len(p),len(p[0]); s=min(m,n)
    r=list(map(sum,p))
    d=4
    h=[[F(1), F(7-i%3,8), F(4-i%3,8), F(1,8), F(0)] for i in range(m)]
    widths=(1, min(2,s), min(3,s),s)
    layers=[[[F(0)]*n for i in range(m)] for j in range(d)]
    nonnested=0
    planned,actual=[],[]
    for j,g in enumerate(widths):
        inc=[r[i]*(h[i][j]-h[i][j+1])/n for i in range(m)]
        planned.append(n*sum(inc))
        def good(i,l): return p[i][l]>=r[i]*h[i][j]/n
        for a in range(0,s,g):
            group=range(a,min(a+g,s))
            if m<=n:
                left=[inc[i] if i in group else F(0) for i in range(m)]
                right=[int(all(good(i,l) for i in group)) for l in range(n)]
            else:
                left=[inc[i] if all(good(i,l) for l in group) else F(0) for i in range(m)]
                right=[int(l in group) for l in range(n)]
            for i,l in product(range(m),range(n)):
                layers[j][i][l]+=left[i]*right[l]
        actual.append(sum(map(sum,layers[j])))
        assert 0<=actual[-1]<=planned[-1]
    for i,l in product(range(m),range(n)):
        stack=[layer[i][l] for layer in layers]
        assert sum(stack)<=p[i][l]
        nonnested+=int(any(x>0 and y==0 for x,y in zip(stack,stack[1:])))
    assert sum(planned)==1
    assert sum((j+1)*b for j,b in enumerate(planned))==sum(r[i]*sum(h[i]) for i in range(m))
    assert sum((j+1)*b for j,b in enumerate(planned))-sum(j*b for j,b in enumerate(actual))<=1+d*(1-sum(actual))
    return nonnested

nonnested=0; count=0
for m,n in [(2,3),(3,2)]:
    for p in tables(m,n):
        nonnested+=verify_packing(p)
        count+=1
assert nonnested>0

def comps(total,n):
    if n==1:
        yield (total,)
        return
    for t in range(total+1):
        for xs in comps(total-t,n-1):
            yield (t,)+xs

# Two independent discretized simplex vectors; exact joint upper-orthant checks.
v=list(comps(5,3))
samples=[tuple(a+2*b for a,b in zip(x,y)) for x,y in product(v,repeat=2)]
N=len(samples)
marg={t:sum(x[0]>=t for x in samples) for t in range(17)}
checks=0
for a,b,c in product(range(17),repeat=3):
    joint=sum(i>=a and j>=b and k>=c for i,j,k in samples)
    assert joint*N*N<=marg[a]*marg[b]*marg[c]
    checks+=1

# R=2,m=n=2: first factor total 1, every second-factor row sums to 1.
# ε=1/2. Test each product term summed over every cell, including zeros.
eps=F(1,2)
stepL=eps/32; stepB=eps/16
nets=0
for coeffs in comps(5,4):
    L=[F(t,5) for t in coeffs]
    LL=[(t//stepL)*stepL for t in L]
    for x,y in product(list(comps(3,2)),repeat=2):
        B=[F(t,3) for t in x+y]
        BB=[(t//stepB)*stepB for t in B]
        q=lambda A,C,i,j: sum(A[2*i+a]*C[2*a+j] for a in range(2))
        loss=[q(L,B,i,j)-q(LL,BB,i,j) for i,j in product(range(2),repeat=2)]
        assert min(loss)>=0 and sum(loss)<=eps/4
        nets+=1
print('PASS',count,'rectangular tables;',nonnested,'nonnested cell traces;',checks,'orthants;',nets,'roundings')

# Certified floor(log s) using s=2^L; atanh(1/3) series remainder.
def log_floor(L,div=1):
    q=F(1,3)
    lo=sum(2*q**(2*i+1)/(2*i+1) for i in range(20))
    hi=lo+2*q**41/(41*(1-q*q))
    l,r=L*lo/div,L*hi/div
    assert l//1==r//1
    return l//1

families=0
for L in (64,256,1024,4096):
    J=log_floor(L)
    K=log_floor(L,8)
    assert K*16>=J and K*8<=J
    for k in (1,7,L//16,L,L**2):
        pi=F(min(J,k),k)
        piK=F(min(K,k),k)
        assert piK>=pi/16
        eta=pi/64
        # (1−exp(−1/4)) > 1/5 and s^(−1/2)=2^(−L/2)
        if L>=256:
            assert F(1,5**K)*eta/(1+eta) > F(1,2**(L//2))
        assert piK/2+(1+eta)*(1-piK)<=1-pi/64
        assert F(k-min(J,k),k*k)<=pi/J
        if k==L*L:
            assert pi < F(1,L)
        if k==7:
            assert pi==1
        families+=1
    # One heavy atom and a diffuse tail: neither endpoint test applies.
    pi=F(1,3)+F(2*(J-1),3*(L*L-1))
    assert F(1,3)<pi<F(1,2)
    families+=1
print('PASS',families,'exact endpoint-prior checks')
