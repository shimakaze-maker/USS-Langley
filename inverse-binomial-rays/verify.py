#!/usr/bin/env python3
"""Exact coefficient and tail checks, plus independent 70-digit evaluations."""

from fractions import Fraction
from math import comb, factorial

import mpmath as mp


def radius(a, b):
    return Fraction((a + b) ** (a + b), a**a * b**b)


def to_mp(value):
    return mp.mpf(value.numerator) / value.denominator


def rising(value, n):
    answer = Fraction(1)
    for offset in range(n):
        answer *= value + offset
    return answer


def normalized_coefficients(k, n):
    a = Fraction(factorial(n) * factorial((k - 1) * n + k - 3),
                 factorial(k * n + k - 1))
    b = Fraction(1, (n + 1) * comb(k * (n + 1), n + 1))
    return a, b, k * (n + 1) * b


def hypergeometric_coefficient(k, shift, n):
    term = radius(1, k - 1) ** (-n)
    for index in range(k - 1):
        term *= rising(Fraction(k - 2 + shift + index, k - 1), n)
    for index in range(1, k):
        term /= rising(Fraction(k + index, k), n)
    return term / ((k - 1) * (k - 2), k, 1)[shift]


def check_coefficients():
    checks = 0
    for k in range(3, 11):
        for n in range(20):
            a, b, c = normalized_coefficients(k, n)
            for shift, expected in enumerate((a, b, c)):
                assert hypergeometric_coefficient(k, shift, n) == expected
                checks += 1
            assert k * b == (k - 1) * ((k - 1) * n + k - 2) * a
    return checks


def series_term(a, b, weight, z, n):
    return z**n * Fraction(n) ** weight / comb((a + b) * n, a * n)


def tail_interval(a, b, weight, z, count):
    """Enclose S_weight(z) using count terms followed by a geometric bound."""
    term = lambda n: series_term(a, b, weight, z, n)
    subtotal = sum(term(n) for n in range(1, count + 1))
    omitted = term(count + 1)
    ratio_bound = (z / radius(a, b)) * Fraction(count + 2, count + 1) ** (weight + 1)
    assert 0 < ratio_bound < 1
    lower_tail = omitted
    if weight == -1:
        lower_tail /= 1 - term(count + 2) / omitted
    return subtotal + lower_tail, subtotal + omitted / (1 - ratio_bound)


def roots(a, b, z):
    k = a + b
    coefficients = [mp.mpf(0)] * (k + 1)
    coefficients[0] = 1
    for exponent in range(a + 1):
        coefficients[k - exponent] -= z * comb(a, exponent) * (-1) ** (a - exponent)
    return mp.polyroots(coefficients, maxsteps=1000, extraprec=100)


def root_values(a, b, z):
    k = a + b
    points = roots(a, b, z)
    inverse_n = a * mp.fsum(mp.log(1 - r) / (k - b * r) for r in points)
    weighted = (z / (to_mp(radius(a, b)) - z)
                + a * b * mp.fsum(r * (1 - r) * mp.log(1 - r) / (k - b * r)**3
                                 for r in points))
    return inverse_n, weighted


def beta_integral(a, b, weight, z):
    """Independently integrate the Euler derivatives of the geometric series."""
    def integrand(t):
        h = t**a * (1 - t)**b
        u = z * h
        numerator = a * z * t**(a - 1) * (1 - t)**b
        if weight == 1:
            numerator *= 1 + u
        return numerator / (1 - u)**(weight + 2)

    assert weight in (-1, 0, 1)
    return mp.quad(integrand, [0, mp.mpf(a) / (a + b), 1])


def close(actual, expected, digits=55):
    tolerance = mp.mpf(10)**(-digits) * max(1, abs(expected))
    assert abs(actual - expected) <= tolerance, (actual, expected)


def certified_digits(interval, digits):
    lower, upper = interval
    lower, upper = (int(bound * 10**digits) for bound in (lower, upper))
    assert lower == upper
    return f"{lower // 10**digits}.{lower % 10**digits:0{digits}d}"


def check_root_formulas():
    cases = [(1, 1), (1, 2), (1, 4), (2, 2), (2, 3), (3, 4)]
    for a, b in cases:
        for ratio in (Fraction(1, 9), Fraction(1, 2)):
            z = radius(a, b) * ratio
            values = root_values(a, b, to_mp(z))
            for weight, value in zip((-1, 0), values):
                close(value, beta_integral(a, b, weight, to_mp(z)))
                lower, upper = tail_interval(a, b, weight, z, 50)
                assert to_mp(lower) < mp.re(value) < to_mp(upper)
                close(mp.im(value), 0)
        complex_z = to_mp(radius(a, b)) * mp.mpc("-0.18", "0.29")
        for weight, value in zip((-1, 0), root_values(a, b, complex_z)):
            close(value, beta_integral(a, b, weight, complex_z))
    return 6 * len(cases)


def check_contiguous_values():
    for k in range(3, 9):
        z = mp.mpf(1)
        points = roots(1, k - 1, z)
        a = -mp.fsum(r * mp.log(1 - r) for r in points)
        p = lambda x: x**k - x + 1
        integral_a = mp.quad(lambda x: ((k - 1) * x - k) / p(x), [1, mp.inf])
        close(a, integral_a)
        b, s_zero = root_values(1, k - 1, z)
        c = k * s_zero
        derivative = lambda r: k * r**(k - 1) - 1
        c_residue = (k / (to_mp(radius(1, k - 1)) - 1)
                     + mp.fsum(k * (k - 1) * r**(k - 2)
                               * mp.log(1 - r) / derivative(r)**3 for r in points))
        close(c, c_residue)
        close(c, 1 + mp.quad(lambda x: 1 / p(x)**2, [1, mp.inf]))
        if k == 3:
            close(c, mp.quad(lambda u: 2 * u / (1 - u*u + u**3)**2, [0, 1]))
            count = 64
            a_partial = sum(normalized_coefficients(3, n)[0] for n in range(count))
            a_upper = a_partial + normalized_coefficients(3, count)[0] / (1 - Fraction(4, 27))
            assert to_mp(a_partial) < mp.re(a) < to_mp(a_upper)
            b_interval = tail_interval(1, 2, -1, Fraction(1), count)
            c_interval = tuple(3 * bound for bound in tail_interval(1, 2, 0, Fraction(1), count))
            for label, interval in zip("ABC", ((a_partial, a_upper), b_interval, c_interval)):
                print(f"{label}_3 normalized = {certified_digits(interval, 22)}…")
            print(f"Integral of 1/(x^3-x+1)^2 = {mp.nstr(mp.re(c) - 1, 24)}…")
    return 19


def bisect(function, left, right):
    for _ in range(200):
        middle = (left + right) / 2
        if function(left) * function(middle) <= 0:
            right = middle
        else:
            left = middle
    return (left + right) / 2


def check_cut_and_critical_behavior():
    a, b = 2, 3
    k = a + b
    boundary = to_mp(radius(a, b))
    cut_x = mp.mpf("1.7") * boundary
    peak = mp.mpf(a) / k
    level = lambda t: t**a * (1 - t)**b - 1 / cut_x
    locations = (bisect(level, mp.mpf(0), peak), bisect(level, peak, mp.mpf(1)))
    density = a * mp.fsum((1 - t) / abs(a - k * t) for t in locations)
    above = root_values(a, b, cut_x + mp.mpc(0, "1e-24"))[0]
    below = root_values(a, b, cut_x - mp.mpc(0, "1e-24"))[0]
    close(above - below, 2 * mp.pi * mp.j * density, digits=20)

    delta = mp.mpf("1e-9")
    z = boundary * (1 - delta)
    for weight in (-1, 0, 1):
        leading = (mp.sqrt(2 * mp.pi * a * b / k) * mp.gamma(weight + mp.mpf("1.5"))
                   * delta**(-weight - mp.mpf("1.5")))
        close(beta_integral(a, b, weight, z), leading, digits=3)


def main():
    mp.mp.dps = 70
    print(f"Exact coefficient equalities checked: {check_coefficients()}")
    print(f"Root and Beta integral comparisons checked: {check_root_formulas()}")
    print(f"Contiguous-family numerical identities checked: {check_contiguous_values()}")
    check_cut_and_critical_behavior()
    print("Cut jump and leading critical behavior checked.")


if __name__ == "__main__":
    main()
