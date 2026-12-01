"""Verify the radius-five obstruction using the existing rational log intervals."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[4]))

from RobinOnePrimeObstructionCertificate import (  # noqa: E402
    LARGE,
    SMALL,
    ca_certificate,
    divisor_ratio,
    log_log_bounds,
    product_of_prime_powers,
    robin_ratio_bounds,
)


MISSING = (29, 31, 37, 41, 43)
ADDITION_CAPS = (999783, 997829, 998034, 999659, 999378)
DELETION_CAPS = (998118, 992462, 988750, 992000, 994414)
DENOMINATOR = 10**6


def pareto_rows(depth, direction):
    primes = (*SMALL, *MISSING) if direction == 1 else tuple(SMALL)
    rows = []
    for group in combinations_with_replacement(primes, depth):
        factors = SMALL.copy()
        for prime in group:
            factors[prime] = factors.get(prime, 0) + direction
        if min(factors.values()) < 0:
            continue
        rows.append((product_of_prime_powers(factors), divisor_ratio(factors)))

    greatest_ratio = Fraction(0)
    frontier = []
    for n, ratio in sorted(rows):
        if ratio > greatest_ratio:
            frontier.append((n, ratio))
            greatest_ratio = ratio
    return len(rows), frontier


def main():
    ca_certificate({2: 4, 3: 2, 5: 1, 7: 1, 11: 1}, 32, 13)
    base_lower, base_upper = robin_ratio_bounds(SMALL)
    for depth, (addition_cap, deletion_cap) in enumerate(
        zip(ADDITION_CAPS, DELETION_CAPS), start=1
    ):
        for direction, cap in ((1, addition_cap), (-1, deletion_cap)):
            count, frontier = pareto_rows(depth, direction)
            for n, ratio in frontier:
                loglog_lower, _ = log_log_bounds(n)
                assert ratio < Fraction(cap, DENOMINATOR) * base_lower * loglog_lower
            print(depth, direction, count, len(frontier), cap)

    improving_group = (2, 3, 7, 29, 31, 37)
    assert product_of_prime_powers(LARGE) == prod(improving_group) * product_of_prime_powers(SMALL)
    assert sum(abs(LARGE.get(p, 0) - SMALL.get(p, 0)) for p in SMALL.keys() | LARGE.keys()) == 6
    large_lower, large_upper = robin_ratio_bounds(LARGE)
    threshold = Fraction(173746, 100000)
    assert base_upper < threshold < large_lower
    assert large_upper < Fraction(89, 50)
    print("Minimum improving distance = 6; threshold 1.73746 lies strictly between the endpoints.")


if __name__ == "__main__":
    main()
