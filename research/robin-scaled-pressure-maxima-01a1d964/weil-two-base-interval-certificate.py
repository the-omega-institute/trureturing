"""Verify the exact two-base interval and the two derivative obstructions."""

from fractions import Fraction
from math import isqrt

SCALE = 10**18
TERMS = 14
END = 30_594
# The reduced log argument lies in [1, 2], so its series parameter is at most 1/3.
LOG_TAIL = Fraction(9, 4 * (2 * TERMS + 1) * 3 ** (2 * TERMS + 1))


def floor_fraction(value):
    return value.numerator // value.denominator


def ceil_fraction(value):
    return -floor_fraction(-value)


def log_partial(numerator, denominator):
    ratio = Fraction(numerator - denominator, numerator + denominator)
    square = ratio * ratio
    power = ratio
    total = Fraction(0)
    for index in range(TERMS):
        total += power / (2 * index + 1)
        power *= square
    return 2 * total


def log_intervals(limit):
    log_two = log_partial(2, 1)
    bounds = [(0, 0)] * (limit + 1)
    for n in range(2, limit + 1):
        exponent = n.bit_length() - 1
        estimate = exponent * log_two + log_partial(n, 2**exponent)
        upper = estimate + (exponent + 1) * LOG_TAIL
        bounds[n] = (floor_fraction(estimate * SCALE), ceil_fraction(upper * SCALE))
    return bounds


def moebius_values(limit):
    mu = [1] * (limit + 1)
    mu[0] = 0
    prime = [True] * (limit + 1)
    for p in range(2, limit + 1):
        if prime[p]:
            for n in range(p, limit + 1, p):
                mu[n] = -mu[n]
                if n != p:
                    prime[n] = False
            for n in range(p * p, limit + 1, p * p):
                mu[n] = 0
    return mu


def inverse_coefficients(mu, limit, equal_mix):
    denominator = 1
    if equal_mix:
        power_of_three = 3
        while power_of_three <= limit:
            denominator *= 2
            power_of_three *= 3

    coefficients = [0] * (limit + 1)
    for n in range(1, limit + 1):
        coefficient = denominator * mu[n]
        if n % 2 == 0:
            coefficient += coefficients[n // 2] if equal_mix else 2 * coefficients[n // 2]
        if equal_mix and n % 3 == 0:
            scaled, remainder = divmod(3 * coefficients[n // 3], 2)
            assert remainder == 0
            coefficient += scaled
        coefficients[n] = coefficient
    return coefficients, denominator


def derivative_numerator_intervals(mu, logs, limit, equal_mix):
    """Bound (2 + log y) A - C on each [n, n+1) in units of 1/SCALE²."""
    coefficients, denominator = inverse_coefficients(mu, limit, equal_mix)
    a_lower = a_upper = c_lower = c_upper = 0
    bounds = []
    for n in range(1, limit + 1):
        coefficient = coefficients[n]
        root = isqrt(n * SCALE * SCALE)
        reciprocal_lower = (SCALE * SCALE) // (root + 1)
        reciprocal_upper = -((-SCALE * SCALE) // root)
        log_lower, log_upper = logs[n]
        a_term_lower = coefficient * reciprocal_lower
        a_term_upper = coefficient * reciprocal_upper
        c_term_lower = a_term_lower * log_lower
        c_term_upper = a_term_upper * log_upper
        a_lower += min(a_term_lower, a_term_upper) // denominator
        a_upper -= (-max(a_term_lower, a_term_upper)) // denominator
        c_lower += min(c_term_lower, c_term_upper) // (denominator * SCALE)
        c_upper -= (-max(c_term_lower, c_term_upper)) // (denominator * SCALE)

        y_log_lower, y_log_upper = 2 * SCALE + log_lower, 2 * SCALE + logs[n + 1][1]
        products = (
            a_lower * y_log_lower,
            a_lower * y_log_upper,
            a_upper * y_log_lower,
            a_upper * y_log_upper,
        )
        bounds.append((min(products) - c_upper * SCALE, max(products) - c_lower * SCALE))
    return bounds


def factorial_leading_coefficient_upper(mu, logs):
    """Bound the majorant's leading coefficient in units of 1/(2*SCALE³)."""
    coefficients, denominator = inverse_coefficients(mu, END, equal_mix=True)
    mass_lower = mass_upper = 0
    log_end_lower, log_end_upper = logs[END]
    for n in range(1, END + 1):
        root = isqrt((n * SCALE * SCALE) // END)
        # Integral from 1 to END/n of f'(u)/u du.
        primitive_lower = 4 * SCALE**2 - (4 * SCALE + log_end_upper - logs[n][0]) * (root + 1)
        primitive_upper = 4 * SCALE**2 - (4 * SCALE + log_end_lower - logs[n][1]) * root
        term1 = coefficients[n] * primitive_lower
        term2 = coefficients[n] * primitive_upper
        mass_lower += min(term1, term2) // (n * denominator)
        mass_upper -= (-max(term1, term2)) // (n * denominator)
    assert mass_lower > 0
    head_upper = (logs[2][1] + logs[3][1]) * mass_upper

    reciprocal_sqrt_upper = isqrt(SCALE**2 // END) + 1
    tail_integral_upper = 2 * (log_end_upper + 2 * SCALE) * reciprocal_sqrt_upper
    extra_upper = 4 * logs[2][1] * tail_integral_upper
    return head_upper + extra_upper


def main():
    mu = moebius_values(END)
    logs = log_intervals(END + 1)
    equal_mix = derivative_numerator_intervals(mu, logs, END, equal_mix=True)
    minimum, cell = min((lower, n) for n, (lower, _) in enumerate(equal_mix[:-1], 1))
    assert 100 * minimum > SCALE * SCALE
    assert equal_mix[-1][1] < 0

    base_two = derivative_numerator_intervals(mu, logs, 896, equal_mix=False)
    assert 10 * base_two[-1][1] < -14 * SCALE * SCALE
    factorial_upper = factorial_leading_coefficient_upper(mu, logs)
    assert 100_000 * factorial_upper < 410_811 * 2 * SCALE**3
    print(f"Outward bounds in units of 1/{SCALE**2}")
    print(f"Equal mix, minimum lower bound on [1, {END}): {minimum} (cell {cell})")
    print(f"Equal mix, upper bound on [{END}, {END + 1}): {equal_mix[-1][1]}")
    print(f"Base 2, upper bound on [896, 897): {base_two[-1][1]}")
    print(f"Factorial leading coefficient upper bound: {factorial_upper}/({2 * SCALE**3})")


if __name__ == "__main__":
    main()
