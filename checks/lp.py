"""Delsarte's linear programming bound for s-subsets of an n-set with pairwise intersections 1 or 2,
divided by the packing bound P = C(n-1,2)/C(s-1,2).  Exact rational arithmetic, no packages.

Used for one remark in Section 7 of the paper. No proof depends on it."""
from fractions import Fraction as F
from math import comb


def ratio(n, s, d, j):
    """E_d(j) / v_d in the Johnson scheme J(n,s), where d = s - |A n B|."""
    e = sum((-1)**t*comb(j, t)*comb(s-j, d-t)*comb(n-s-j, d-t) for t in range(min(j, d)+1))
    return F(e, comb(s, d)*comb(n-s, d))


def lp(n, s):
    """max 1 + a + b subject to a, b >= 0 and 1 + a E(s-1)/v + b E(s-2)/v >= 0 on every eigenspace."""
    rows = [(F(1), F(0), F(0)), (F(0), F(1), F(0))]
    rows += [(ratio(n, s, s-1, j), ratio(n, s, s-2, j), F(1)) for j in range(1, min(s, n-s)+1)]
    best = F(0)
    for i, (a, b, c) in enumerate(rows):
        for p, q, r in rows[:i]:
            det = a*q-b*p
            if det:
                x, y = (b*r-c*q)/det, (c*p-a*r)/det
                if all(u*x+v*y+w >= 0 for u, v, w in rows):
                    best = max(best, 1+x+y)
    return best


if __name__ == '__main__':
    for s in range(5, 13):
        n0 = (s-1)**2+2
        line = []
        for n in (n0-1, n0, n0+1, 2*s*s):
            line.append(lp(n, s)/F((n-1)*(n-2), (s-1)*(s-2)))
        assert line[1] == 1 and all(x > 1 for x in line[:1]+line[2:])
        print(f's={s:2}  n=(s-1)^2+1, +2, +3 and 2s^2:', *(f'{float(x):.4f}' for x in line))
