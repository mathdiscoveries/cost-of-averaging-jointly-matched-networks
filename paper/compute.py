"""Numbers of the paper: the rate, the cost and the least average cost.

The signs behind the threshold depths are checked with rational numbers.
The cost table and the contact points use floating point numbers.
For each entry of the cost table, we compare the formula for the least
average cost with the lower convex hull on a grid of rates. The depth-20
example uses the common tangent alone for the mixed cost. No proof
depends on these numerical approximations.
"""
from fractions import Fraction as Q
from math import ceil, exp, log, sqrt

from ouropen_emit import Emitter


def rate(k, u):
    """J_k(u) for 1/k <= u < 1."""
    return -(log(k * u) + (k-1) * log(k * (1-u) / (k-1))) / (2 * (k-1))


def bisect(f, lo, hi, steps=200):
    """A sign change of f, with f(lo) < 0 <= f(hi)."""
    for _ in range(steps):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
    return hi


def inverse(k, r):
    if r == 0:
        return 1 / k
    return bisect(lambda u: rate(k, u) - r, 1 / k, 1 - 1e-15)


def cost(k, L, r):
    return (1 - inverse(k, r)**L)**2


def slope(k, L, u):
    """The derivative of the cost, at the rate J_k(u)."""
    return -4 * L * (k-1) * u**L * (1-u) * (1-u**L) / (k*u - 1)


def curvature(k, L, u):
    """D_{k,L}(u), which has the sign of the second derivative."""
    return u/(1-u) + k*u/(k*u-1) + L*u**L/(1-u**L) - L


def curvature_slope(k, L, u):
    return (1/(1-u)**2 - k/(k*u-1)**2 + L**2 * u**(L-1) / (1-u**L)**2)


def threshold(k):
    return {2: 7, 3: 5, 4: 4}.get(k, 3 if k <= 11 else 2)


def contacts(k, L):
    """The values of u at the two points of the common tangent."""
    if L < threshold(k):
        return None
    low = min((curvature(k, L, 1/k + (1-1/k) * i/4000), i)
              for i in range(1, 4000))[1]
    mid = 1/k + (1-1/k) * low/4000
    a = bisect(lambda u: -curvature(k, L, u), 1/k + 1e-12, mid)
    b = bisect(lambda u: curvature(k, L, u), mid, 1 - 1e-12)

    def outer(v):
        left = bisect(lambda u: slope(k, L, u) - v, 1/k + 1e-13, a)
        right = bisect(lambda u: slope(k, L, u) - v, b, 1 - 1e-13)
        return left, right

    def area(v):
        s, t = outer(v)
        return ((1-t**L)**2 - (1-s**L)**2 - v * (rate(k, t) - rate(k, s)))

    return outer(bisect(lambda v: -area(v), slope(k, L, b), slope(k, L, a)))


def least(k, L, x):
    """C_{k,L}(x) by the common tangent."""
    pair = contacts(k, L)
    if pair:
        s, t = (rate(k, u) for u in pair)
        if s < x < t:
            hs, ht = ((1 - u**L)**2 for u in pair)
            return hs + (ht-hs) * (x-s) / (t-s)
    return cost(k, L, x)


def least_by_hull(k, L, x, n=6000):
    """C_{k,L}(x) by the lower convex hull of points on the graph."""
    hull = []
    for i in range(n):
        u = 1/k + (1-1/k) * i/n
        p = (rate(k, u), (1 - u**L)**2)
        while len(hull) > 1:
            (x1, y1), (x2, y2) = hull[-2:]
            if (x2-x1) * (p[1]-y1) > (y2-y1) * (p[0]-x1):
                break
            hull.pop()
        hull.append(p)
    for (x1, y1), (x2, y2) in zip(hull, hull[1:]):
        if x1 <= x <= x2:
            return y1 + (y2-y1) * (x-x1) / (x2-x1)
    raise ValueError(x)


POSITIVE = ((2, 6, Q(11, 16)), (3, 4, Q(6, 11)), (4, 3, Q(5, 11)),
            (11, 2, Q(4, 15)))
NEGATIVE = ((2, 7, Q(2, 3)), (3, 5, Q(1, 2)), (4, 4, Q(1, 2)),
            (5, 3, Q(2, 5)), (12, 2, Q(1, 4)))
MODELS = ((2, 'A'), (3, 'B'), (5, 'C'), (10, 'D'))
COLUMNS = ((2, .1, 'a'), (2, .5, 'b'), (4, .1, 'c'), (4, .5, 'd'),
           (8, .1, 'e'), (8, .5, 'f'))


if __name__ == '__main__':
    out = Emitter()
    out.check('positive tangents', all(
        curvature(k, L, v) + (z-v) * curvature_slope(k, L, v) > Q(1, 200)
        for k, L, v in POSITIVE for z in (Q(1, k), Q(1))))
    out.check('negative values', all(
        curvature(k, L, v) < -Q(1, 100) for k, L, v in NEGATIVE))
    out.check('inverse for two models', all(
        abs(inverse(2, r) - (1 + sqrt(1 - exp(-2*r))) / 2) < 1e-12
        for r in (.01, .1, .5, 1, 3)))
    for k, name in MODELS:
        for L, x, column in COLUMNS:
            value = least(k, L, x)
            out.check(f'two methods, k={k}, L={L}, budget {x}',
                      abs(value - least_by_hull(k, L, x)) < 2e-5)
            out.emit('c' + name + column, f'{value:.3f}')
    for (k, L, _), name in zip(NEGATIVE, 'ABCDE'):
        s, t = (rate(k, u) for u in contacts(k, L))
        out.emit('lo' + name, f'{s:.4f}')
        out.emit('hi' + name, f'{t:.4f}')
    s, t = contacts(2, 20)
    out.emit('uLo', f'{s:.3f}')
    out.emit('uHi', f'{t:.3f}')
    out.emit('rLo', f'{rate(2, s):.3f}')
    out.emit('rHi', f'{rate(2, t):.3f}')
    out.emit('equal', f'{cost(2, 20, .5):.3f}')
    out.emit('mixed', f'{least(2, 20, .5):.3f}')
    out.emit('share', f'{(.5-rate(2, s)) / (rate(2, t)-rate(2, s)):.3f}')
    out.emit('blocks', str(ceil(exp(.5 * 20))))
    out.save()
