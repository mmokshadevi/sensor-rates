"""Cross-check Paired-clocks.tex. Python 3, SymPy and NumPy.

Only the symbolic part is exact. The finite clock checks use double precision.
"""

import itertools as it
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
import sympy as sp


def exact():
    p, w, a, b, l = sp.symbols("p w a b l", real=True)
    c = a + sp.I * b
    m = sp.Matrix([[1, 0, 0, 0], [0, 0, 0, 1],
                   [1, 0, 1-c*p, -c*w], [0, 1, -c*w, 1-c*(1-p)]])
    g = a**2+b**2
    h = l**2-3*l+1
    expected = h**2+(g-2*a)*(p-l)*h-g*p*(1-p)
    computed = (m.H*m-l*sp.eye(4)).det()
    assert sp.rem(sp.expand(computed-expected), w**2-p*(1-p), w) == 0
    assert (sp.expand(expected.subs(l, 0) - ((1-a*p)**2+(b*p)**2)) == 0)
    t = sp.symbols("t", real=True)
    q = sp.expand(expected.subs({a: 3, b: 0, p: (1-t)/3}))
    assert sp.expand(q-(l**4-9*l**3+(21-t)*l*l+(3*t-12)*l+t*t)) == 0
    lo = sp.Poly(4*q.subs(t, -sp.Rational(1, 2)), l)
    assert lo.count_roots(0, sp.Rational(1, 50)) == 1
    left, right = (sp.Rational(n, 10**15) for n in (19094549236771, 19094549236772))
    assert lo.eval(left) > 0 and lo.eval(right) < 0
    assert sp.Rational(723677874, 10**8)**2*right < 1
    assert sp.Rational(723677875, 10**8)**2*left > 1
    print("Exact four-channel determinant, quartic and root enclosure passed.")


def projection(d, m):
    # The stripe can be moved by a common modulation.
    f = np.fft.fft(np.eye(d*m), axis=0, norm="ortho")[:m]
    return f.conj().T @ f


def full(k, missing_a, missing_b):
    n = len(k)
    eye = np.eye(n)
    zero = np.zeros_like(eye)
    a = np.hstack((eye, zero))
    b = np.hstack((zero, eye))
    mix = np.hstack((eye, k))
    c_seen = sorted(set(missing_a) | set(missing_b))
    return np.vstack((np.delete(a, missing_a, 0),
                      np.delete(b, missing_b, 0), mix[c_seen]))


def paired(i, d, k):
    return [d*j+offset for j in i for offset in (0, k)]


def all_clocks():
    for m in (2, 4, 6):
        n = 3*m
        p = projection(3, m)
        k = np.eye(n)-3*p
        low, high, total = 10., 0., 0
        for i in it.combinations(range(m), m//2):
            b = paired(i, 3, 1)
            for a in it.combinations(sorted(set(range(n))-set(b)), m):
                s = np.linalg.svd(full(k, a, b), compute_uv=False)
                low, high, total = min(low, s[-1]), max(high, s[0]), total+1
        assert total == {2: 12, 4: 420, 6: 18480}[m]
        assert low**2 >= .019094549236771 and high <= 1+np.sqrt(2)+1e-12
        print(f"{n:2d} ticks, {total:5d} balanced paired masks, worst inverse {1/low:.9f}, norm {high:.9f}")


def block(p, c):
    z = np.sqrt(max(p*(1-p), 0.))
    return np.array([[1, 0, 0, 0], [0, 0, 0, 1],
                     [1, 0, 1-c*p, -c*z], [0, 1, -c*z, 1-c*(1-p)]])


def random_tests():
    rng = np.random.default_rng(3112026)
    count = 0
    for d in range(2, 8):
        for k in range(1, d//2+1):
            for m in range(1, 9):
                p = projection(d, m)
                n = len(p)
                b = paired(rng.choice(m, size=(m+1)//2, replace=False), d, k)
                ev = np.linalg.eigvalsh(p[np.ix_(b, b)])
                assert min(abs(d*ev-1)) >= np.cos(np.pi*k/d)-1e-11
                assert ev.min() > -1e-11 and ev.max() < 2/d+1e-11
                other = sorted(set(range(n))-set(b))
                a = [j for j in other if rng.random() < .5]
                for c in (0., 2., 3., 6., 1.+2.j, rng.normal()+1j*rng.normal()):
                    mat = full(np.eye(n)-c*p, a, b)
                    s = np.linalg.svd(mat, compute_uv=False)
                    bounds = np.concatenate([np.linalg.svd(block(t, c), compute_uv=False)
                                             for t in (0., *ev)])
                    assert bounds.min()-1e-10 <= s[-1] and s[0] <= bounds.max()+1e-10
                    count += 1
    print(f"{count} additional direct matrix checks passed.")


if __name__ == "__main__":
    exact()
    all_clocks()
    random_tests()
