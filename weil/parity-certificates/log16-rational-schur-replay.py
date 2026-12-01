"""Reconstruct and check a literal rational Schur weight on (1, 16]."""

import argparse
from bisect import bisect_left
from fractions import Fraction
from math import isqrt

SCALE = 2**40
CAP = Fraction(36_629_393_923, 10_000_000_000)
SMALL_CAP = Fraction(36_629, 10_000)
PATCHED_CELLS = (
    (Fraction(9, 4), Fraction(1024, 455)),
    (Fraction(455, 64), Fraction(64, 9)),
)
SHIFTS = ((2, 2), (3, 3), (4, 2), (5, 5), (7, 7), (8, 2), (9, 3), (11, 11), (13, 13))
ENDPOINTS = (Fraction(1), Fraction(16))


def weight_bounds(n, p):
    ratio = Fraction(p - 1, p + 1)
    log_lower = sum(2 * ratio ** (2 * j + 1) / (2 * j + 1) for j in range(128))
    log_upper = log_lower + 2 * ratio**257 / (1 - ratio**2)
    sqrt_floor = isqrt(n * SCALE**2)
    lower = log_lower * SCALE**2 / (sqrt_floor + 1)
    upper = log_upper * SCALE**2 / sqrt_floor
    return lower.__floor__(), upper.__ceil__()


def mapped_points(x, n):
    return x * n, x / n


def refined_cuts(old_cuts):
    cuts = set(ENDPOINTS)
    for n, _ in SHIFTS:
        cuts.update(y for x in old_cuts for y in mapped_points(x, n) if 1 < y < 16)
    return sorted(cuts)


def locate_cell(cuts, x):
    if not 1 < x <= 16:
        return None
    return bisect_left(cuts, x) - 1


def mapped_values(cuts, values, left, right, n):
    left_maps = mapped_points(left, n)
    right_maps = mapped_points(right, n)
    for mapped_left, mapped_right in zip(left_maps, right_maps):
        cell = locate_cell(cuts, mapped_right)
        if cell is None:
            assert mapped_right <= 1 or 16 <= mapped_left
            yield 0
        else:
            assert cuts[cell] <= mapped_left < mapped_right <= cuts[cell + 1]
            yield values[cell]


def main(small_cap=False):
    bounds = {n: weight_bounds(n, p) for n, p in SHIFTS}
    cuts, values = list(ENDPOINTS), [SCALE]
    counts = []
    for _ in range(5):
        refined = refined_cuts(cuts)
        next_values = []
        for left, right in zip(refined, refined[1:]):
            next_values.append(sum(
                bounds[n][0] * v // SCALE
                for n, _ in SHIFTS
                for v in mapped_values(cuts, values, left, right, n)
            ))
        cuts, values = refined, next_values
        counts.append(len(values))

    cap = CAP
    if small_cap:
        cap = SMALL_CAP
        for left, right in PATCHED_CELLS:
            cell = locate_cell(cuts, right)
            assert (cuts[cell], cuts[cell + 1]) == (left, right)
            assert values[cell] == 728_988_809_094_883
            values[cell] = 728_996_648_932_153

    assert min(values) > 0
    check_cuts = refined_cuts(cuts)
    maximum = Fraction(0)
    maximum_cell = None
    for left, right in zip(check_cuts, check_cuts[1:]):
        old_cell = locate_cell(cuts, right)
        assert old_cell is not None and cuts[old_cell] <= left
        numerator = sum(
            bounds[n][1] * sum(mapped_values(cuts, values, left, right, n))
            for n, _ in SHIFTS
        )
        denominator = SCALE * values[old_cell]
        assert numerator * cap.denominator < denominator * cap.numerator
        row = Fraction(numerator, denominator)
        if row > maximum:
            maximum, maximum_cell = row, (left, right)

    print("Scaled primitive intervals:", bounds)
    print("Refinement sizes:", *counts, len(check_cuts) - 1)
    print("Weight numerator range:", min(values), max(values))
    print("Maximum row bound:", maximum, "on", maximum_cell)
    print("Every rational row is strictly below", cap)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--small-cap", action="store_true")
    main(parser.parse_args().small_cap)
