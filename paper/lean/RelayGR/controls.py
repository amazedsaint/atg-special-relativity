"""Geometric and FLRW controls, using Python's standard library.

The first table evaluates closed-form geodesic lengths in double precision.
The second uses rational arithmetic, with rounded output for the finite
differences. These are synthetic checks of the estimators.
"""
from fractions import Fraction as Q
from math import asin, asinh, sin, sinh, sqrt, tan, tanh


def estimate(ell, area_radius, inverse):
    # In unit curvature let S be sin or sinh and R=S(r) the area radius.
    # The cosine rule for 120 degrees gives S(d/2) = sqrt(3) R / 2.
    r = inverse(area_radius)
    side = 2 * inverse(sqrt(3) * area_radius / 2)
    W = 3 * side / 2
    return 24 * (1 - 2 * W / (sqrt(3) * 3 * r)) / ell**2


def geometry():
    print("Geometry                 ell=0.100    ell=0.050    ell=0.025    limit")
    for name, S, inverse, target in [
        ("Ultrastatic spherical", sin, asin, 1),
        ("Ultrastatic hyperbolic", sinh, asinh, -1),
        ("de Sitter", tanh, asin, 1),
        ("anti-de Sitter", tan, asinh, -1),
    ]:
        values = [estimate(t, S(t), inverse) for t in (0.1, 0.05, 0.025)]
        errors = [abs(k - target) for k in values]
        assert all(3.9 < a / b < 4.1 for a, b in zip(errors, errors[1:]))
        print(f"{name:23s}", *(f"{k:12.8f}" for k in values), f"{target:6d}")


def flrw(s, x):
    F = x**3 * (4*x**2 - 1)**2 * (x**2 - 1)
    p = 144*x**8 - 168*x**6 + 45*x**4 - 3*x**2
    t = x + s * F / 3000
    Y = (1 + s * p / 3000) * (1 - abs(x))
    return t, Y


def sided_jets(s, h):
    # Interpolate in physical time at the switch and two points on one
    # side. The physical time steps are unequal, so use divided differences.
    t, y = flrw(s, h)
    u, z = flrw(s, 2*h)
    m = (y - 1) / t
    quadratic = ((z - y) / (u - t) - m) / u
    return m - t * quadratic, 2 * quadratic


def samples():
    print("s    step in eta       H estimate       scalar estimate   scalar at 0")
    for s in (1, -1):
        for i in range(-2, 3):
            x = Q(i, 2)
            assert flrw(s, x) == (x, 1 - abs(x))
        target = -s * Q(3, 250)
        last_error = 1
        for n in (100, 1000, 10000):
            h = Q(1, n)
            l, ll = sided_jets(s, -h)
            r, rr = sided_jets(s, h)
            H, A = (l + r) / 2, (ll + rr) / 2
            scalar = 6 * (A + H**2)
            assert H == 0 and abs(scalar - target) < last_error
            last_error = abs(scalar - target)
            print(f"{s:2d}   {str(h):>10}   {float(H):14.10f}"
                  f"   {float(scalar):18.12f}   {str(target):>10}")
        assert last_error < Q(1, 100000)


if __name__ == "__main__":
    geometry()
    samples()
