"""Exact rational checks for the Robin one-prime comparison examples."""

from fractions import Fraction
from functools import lru_cache
from math import isqrt, prod


SCALE = 10**22
TERMS = 28
SMALL = {2: 5, 3: 3, 5: 2, 7: 1, 11: 1, 13: 1, 17: 1, 19: 1, 23: 1}
LARGE = {2: 6, 3: 4, 5: 2, 7: 2, 11: 1, 13: 1, 17: 1, 19: 1, 23: 1, 29: 1, 31: 1, 37: 1}


def outward(lower, upper):
    return Fraction((lower * SCALE).__floor__(), SCALE), Fraction((upper * SCALE).__ceil__(), SCALE)


def log_series(x):
    """Bound log(x) for 1 <= x <= 2 by a positive series and its tail."""
    assert 1 <= x <= 2
    t = (x - 1) / (x + 1)
    t_squared = t * t
    power = t
    partial = Fraction(0)
    for j in range(TERMS):
        partial += power / (2 * j + 1)
        power *= t_squared
    return outward(2 * partial, 2 * (partial + power / ((2 * TERMS + 1) * (1 - t_squared))))


LOG_TWO = log_series(Fraction(2))


@lru_cache
def log_bounds(x):
    x = Fraction(x)
    assert x >= 1
    shifts = 0
    while x >= 2:
        x /= 2
        shifts += 1
    lower, upper = log_series(x)
    return lower + shifts * LOG_TWO[0], upper + shifts * LOG_TWO[1]


def log_log_bounds(n):
    lower, upper = log_bounds(n)
    return log_bounds(lower)[0], log_bounds(upper)[1]


def product_of_prime_powers(factors):
    return prod(prime**exponent for prime, exponent in factors.items())


def divisor_ratio(factors):
    return prod(
        Fraction(prime**(exponent + 1) - 1, (prime - 1) * prime**exponent)
        for prime, exponent in factors.items()
    )


def robin_ratio_bounds(factors):
    ratio = divisor_ratio(factors)
    lower, upper = log_log_bounds(product_of_prime_powers(factors))
    return ratio / upper, ratio / lower


def ca_certificate(factors, denominator, first_missing):
    """The first excluded prime and the consecutive levels bound all others."""
    primes = [
        n for n in range(2, first_missing + 1)
        if all(n % divisor for divisor in range(2, isqrt(n) + 1))
    ]
    assert primes[-1] == first_missing and set(primes[:-1]) == factors.keys()
    for prime, exponent in factors.items():
        p0 = prime**exponent - 1
        p1 = prime**(exponent + 1) - 1
        p2 = prime**(exponent + 2) - 1
        assert p1**denominator > prime**(denominator + 1) * p0**denominator
        assert p2**denominator < prime**(denominator + 1) * p1**denominator
    assert (first_missing + 1)**denominator < first_missing**(denominator + 1)


def local_obstruction():
    small = product_of_prime_powers(SMALL)
    large = product_of_prime_powers(LARGE)
    assert small == 160626866400
    assert large == 224403121196654400 and large % small == 0
    ca_certificate(SMALL, 80, 29)
    ca_certificate(LARGE, 140, 41)
    small_lower, _ = robin_ratio_bounds(SMALL)
    _, small_upper = robin_ratio_bounds(SMALL)
    for prime in (*SMALL, 29):
        increased = {**SMALL, prime: SMALL.get(prime, 0) + 1}
        assert robin_ratio_bounds(increased)[1] < Fraction(4999, 5000) * small_lower
    for prime in SMALL:
        decreased = {**SMALL, prime: SMALL[prime] - 1}
        assert robin_ratio_bounds(decreased)[1] < Fraction(999, 1000) * small_lower
    assert robin_ratio_bounds(LARGE)[0] > Fraction(50001, 50000) * small_upper

    smaller = {**SMALL, 23: 0}
    larger = {**SMALL, 2: SMALL[2] + 1}
    cap = Fraction(17373, 10000)
    assert robin_ratio_bounds(smaller)[1] < cap
    assert robin_ratio_bounds(larger)[1] < cap
    assert small_lower > cap
    assert small_lower - max(robin_ratio_bounds(smaller)[1], robin_ratio_bounds(larger)[1]) > Fraction(3, 8000)

    price_floor = Fraction(11923264255, 10**12)
    price_ceiling = Fraction(11923264256, 10**12)
    x_lower, x_upper = log_bounds(small)
    log_x_lower, log_x_upper = log_log_bounds(small)
    assert price_floor < 1 / (x_upper * log_x_upper)
    assert 1 / (x_lower * log_x_lower) < price_ceiling
    for prime, exponent in SMALL.items():
        selected_sum = sum(prime**j for j in range(1, exponent + 1))
        next_sum = selected_sum + prime**(exponent + 1)
        log_p_low, log_p_high = log_bounds(prime)
        assert price_ceiling < log_bounds(Fraction(selected_sum + 1, selected_sum))[0] / log_p_high
        assert log_bounds(Fraction(next_sum + 1, next_sum))[1] / log_p_low < price_floor
    assert log_bounds(Fraction(30, 29))[1] / log_bounds(29)[0] < price_floor


def finite_boundary():
    last = 65520
    divisor_sums = [0] * (last + 1)
    for divisor in range(1, last + 1):
        for multiple in range(divisor, last + 1, divisor):
            divisor_sums[multiple] += divisor
    cap = Fraction(89, 50)
    for first in range(5041, last + 1, 128):
        lower, _ = log_log_bounds(first)
        for n in range(first, min(last + 1, first + 128)):
            assert Fraction(divisor_sums[n], n) < cap * lower, n
    harmonic = sum(Fraction(1, k) for k in range(1, 1001))
    assert harmonic - log_bounds(1001)[1] > log_bounds(cap)[1]


if __name__ == "__main__":
    local_obstruction()
    finite_boundary()
    print("Robin one-prime comparison and finite boundary verified with exact rational intervals.")
