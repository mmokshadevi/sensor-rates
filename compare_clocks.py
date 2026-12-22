#!/usr/bin/env python3
"""All three- and six-tick clocks at two-thirds duty for two systems with identical rank budgets.

Run: python compare_clocks.py
Python 3 standard library only. Integer pairs denote a + b*z, z^2+z+1=0.
The determinant expansion is small enough to compute without division.
"""
from functools import lru_cache
from itertools import product, combinations

ZERO = (0,0)
ONE = (1,0)
POWERS = (ONE,(0,1),(-1,-1))
CLOCK = range(3)


def plus(x,y):
    return x[0]+y[0],x[1]+y[1]


def times(x,y):
    a,b = x
    c,d = y
    return a*c-b*d, a*d+b*c-b*d


def determinant(rows):
    n = len(rows)
    assert all(len(row)==n for row in rows)

    @lru_cache(None)
    def minor(cols):
        if not cols:
            return ONE
        i = n-len(cols)
        val = ZERO
        for k,j in enumerate(cols):
            if rows[i][j]==ZERO:
                continue
            term = times(rows[i][j],minor(cols[:k]+cols[k+1:]))
            if k%2:
                term = -term[0],-term[1]
            val = plus(val,term)
        return val
    return minor(tuple(range(n)))


def measurement_matrix(missing,h):
    # The six input coordinates are the three folded frequencies
    # of u followed by the three of v. Rows are grouped by sensor.
    rows = []
    for sensor,omit in enumerate(missing):
        for r in CLOCK:
            if r==omit:
                continue
            u = [POWERS[(r*k)%3] if sensor!=1 else ZERO for k in CLOCK]
            v = [times(POWERS[(r*k)%3],((0,1,h[k])[sensor],0)) for k in CLOCK]
            rows.append(u+v)
    return rows


def succeeds(missing,h):
    return determinant(measurement_matrix(missing,h))!=ZERO


def cut_rank(h,S):
    # At each of the three spectral thirds, compute the dimension of
    # the row span for the requested sensors. Work in units of 1/3.
    result = 0
    for value in h:
        rows = [(1,0),(0,1),(1,value)]
        if any(rows[i][0]*rows[j][1]!=rows[i][1]*rows[j][0]
               for i,j in combinations(S,2)):
            result += 2
        elif S:
            result += 1
    return result


SIX = (ONE,(1,1),(0,1),(-1,0),(-1,-1),(0,-1))


def nonsingular(rows):
    # Fraction-free elimination in Z[z], z a primitive cube root.
    # Work in the integral domain. Only the zero/nonzero verdict matters.
    A = [r[:] for r in rows]
    n = len(A)
    assert all(len(r)==n for r in A)
    for k in range(n):
        pos = next((i for i in range(k,n) if A[i][k]!=ZERO),None)
        if pos is None:
            return False
        A[k],A[pos] = A[pos],A[k]
        lead = A[k][k]
        for i in range(k+1,n):
            val = A[i][k]
            if val != ZERO:
                for j in range(k+1,n):
                    u = times(lead,A[i][j])
                    v = times(val,A[k][j])
                    A[i][j] = u[0]-v[0],u[1]-v[1]
                A[i][k] = ZERO
    return True


def six_table(h):
    rows = {}
    for j in range(3):
        for tick in range(6):
            row = []
            for block in (0,1):
                for freq in range(6):
                    mult = int(j==block) if j!=2 else (1 if block==0 else h[freq])
                    row.append(times((mult,0),SIX[tick*freq%6]))
            rows[j,tick] = row
    return rows


def six_ok(T,m):
    return nonsingular([T[j,t] for j in range(3) for t in range(6) if t not in m[j]])


def six_ticks():
    flat = six_table((1,1,1,1,1,1))
    stripe = six_table((1,1,-2,-2,1,1))
    pairs = list(combinations(range(6),2))
    nf = ns = both = tested = 0
    for A,B,C in product(pairs,repeat=3):
        tested += 1
        u = six_ok(flat,(A,B,C))
        v = six_ok(stripe,(A,B,C))
        assert u == (len(set(A+B+C))==6)
        if u:
            assert v == (B[1]-B[0]!=3)
        if not set(A).isdisjoint(C):
            assert not v
        else:
            R = set(range(6))-set(A)-set(C)
            common = R & set(B)
            if common:
                # The row and column at a shared tick have a zero diagonal.
                # Off-diagonal entries vanish exactly at the opposite tick.
                h = next(iter(common))
                assert v == ((h+3)%6 not in R|set(B))
            else:
                assert v
        nf += int(u)
        ns += int(v)
        both += int(u and v)
    assert (tested,nf,ns,both)==(3375,90,1044,72)
    assert six_ok(flat,((2,3),(0,1),(4,5)))
    assert six_ok(stripe,((2,3),(0,1),(4,5)))
    print('Six ticks: 3,375 schedules. Flat 90, striped 1,044, common 72.')


def is_prime(p):
    from math import isqrt
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def rank_mod(A,p):
    # Every square matrix supplied here has exactly q rows and q columns.
    A = [r[:] for r in A]
    for i in range(len(A)):
        k = next((j for j in range(i,len(A)) if A[j][i]),None)
        if k is None:
            return False
        A[i],A[k] = A[k],A[i]
        inv = pow(A[i][i],-1,p)
        for j in range(i+1,len(A)):
            c = A[j][i]*inv % p
            if c:
                for s in range(i+1,len(A)):
                    A[j][s] = (A[j][s]-c*A[i][s])%p
    return True


def common_schedule(q):
    # Check the proposed period 3q schedule at a primitive root in a
    # finite field. A nonzero specialized determinant proves nonvanishing
    # over C. A zero is inconclusive, so a failed attempt can try a new prime.
    N = 3*q
    B = [3*i+j for i in range(q//2) for j in (0,1)]
    if q%2:
        B.append(N-1)
    assert len(set(B))==q
    for m in range(1,1000):
        p = m*N+1
        if not is_prime(p):
            continue
        for a in range(2,p):
            root = pow(a,m,p)
            if all(pow(root,j,p)!=1 for j in range(1,N) if N%j==0):
                break
        assert pow(root,N,p)==1 and all(pow(root,j,p)!=1 for j in range(1,N))
        # Kernel of q times the filter. No division in the matrix entries.
        v = [(q*int(d==0)-sum(pow(root,(d*j)%N,p) for j in range(q,2*q)))%p
             for d in range(N)]
        if rank_mod([[v[(i-j)%N] for j in B] for i in B],p):
            return True
    return False


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    flat = (1,1,1)
    striped = (1,-2,1)
    for k in range(4):
        for group in combinations(CLOCK,k):
            assert cut_rank(flat,group)==cut_rank(striped,group)==3*min(2,k)
    good = [set(),set()]
    for m in product(CLOCK,repeat=3):
        a,b,c = m
        flat_ok = succeeds(m,flat)
        striped_ok = succeeds(m,striped)
        assert flat_ok == (len(set(m))==3)
        assert striped_ok == (a!=c and b in (a,c))
        if flat_ok:
            good[0].add(m)
        if striped_ok:
            good[1].add(m)
    assert tuple(map(len,good))==(6,12) and not good[0]&good[1]
    # At times 0,1,2 read AB, BC, CA respectively.
    assert (1,2,0) in good[0] and (1,2,0) not in good[1]
    # At times 0,1,2 read ABC, BC, A respectively.
    assert (1,2,2) not in good[0] and (1,2,2) in good[1]
    print('Identical cut ranks for all 8 channel subsets.')
    print('All 27 two-out-of-three schedules tested by exact determinants.')
    print('Flat multiplier: 6 work. Striped multiplier: 12 work. Common: 0.')


if __name__ == '__main__':
    main()
    six_ticks()
    assert all(common_schedule(q) for q in range(2,81))
    print('Common construction also verified for every q from 2 through 80.')
