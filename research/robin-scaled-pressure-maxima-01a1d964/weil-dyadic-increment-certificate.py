"""Certify the sign of the literal dyadic Weil increment on [1, limit]."""

import argparse
import json
from math import isqrt
from pathlib import Path
from runpy import run_path


BASE = run_path(str(Path(__file__).with_name("weil-two-base-interval-certificate.py")))
SCALE = BASE["SCALE"]


def floor_div_interval(lower, upper, denominator):
    return lower // denominator, -((-upper) // denominator)


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def subtract(left, right):
    return left[0] - right[1], left[1] - right[0]


def multiply(left, right):
    endpoints = [first * second for first in left for second in right]
    return floor_div_interval(min(endpoints), max(endpoints), SCALE)


def times(value, coefficient):
    lower, upper = value[0] * coefficient, value[1] * coefficient
    return min(lower, upper), max(lower, upper)


def magnitude(value):
    return max(abs(value[0]), abs(value[1]))


def prefix_moments(logs, mu):
    a = [(0, 0)]
    b = [(0, 0)]
    c = [(0, 0)]
    for n in range(1, len(mu)):
        if mu[n] == 0:
            a.append(a[-1])
            b.append(b[-1])
            c.append(c[-1])
            continue
        reciprocal = floor_div_interval(SCALE, SCALE, n)
        # root <= SCALE*sqrt(n) < root+1.
        root = isqrt(n * SCALE**2)
        reciprocal_root = SCALE**2 // (root + 1), -((-SCALE**2) // root)
        a.append(add(a[-1], times(reciprocal, mu[n])))
        b.append(add(b[-1], times(reciprocal_root, mu[n])))
        c.append(add(c[-1], times(multiply(reciprocal_root, logs[n]), mu[n])))
    return a, b, c


def cell_coefficients(index, a, b, c, root_two, log_two):
    n1, n2, n4 = index // 4, index // 2, index
    q_plus_one = add(root_two, (SCALE, SCALE))
    q_plus_two = add(root_two, (2 * SCALE, 2 * SCALE))
    root_coefficient = times(
        add(subtract(times(a[n4], 2), multiply(q_plus_two, a[n2])),
            multiply(root_two, a[n1])), 4,
    )
    log_coefficient = subtract(subtract(multiply(q_plus_one, b[n2]), b[n4]),
                               multiply(root_two, b[n1]))
    constant = add(
        add(subtract(c[n4], multiply(q_plus_one, c[n2])), multiply(root_two, c[n1])),
        add(times(log_coefficient, 4),
            multiply(log_two, subtract(multiply(q_plus_one, b[n2]), times(b[n4], 2)))),
    )
    return root_coefficient, log_coefficient, constant


def endpoint_values(index, logs, log_two):
    root = isqrt(index * SCALE**2)
    root_of_x = floor_div_interval(root, root + 1, 2)
    log_x = subtract(logs[index], times(log_two, 2))
    return root_of_x, log_x


def endpoint_upper(coefficients, inputs):
    a, b, c = coefficients
    root, log_x = inputs
    return add(add(multiply(a, root), multiply(b, log_x)), c)[1]


def certify(limit):
    upper_grid = 4 * limit
    mu = BASE["moebius_values"](upper_grid)
    logs = BASE["log_intervals"](upper_grid)
    a, b, c = prefix_moments(logs, mu)

    root = isqrt(2 * SCALE**2)
    root_two = root, root + 1
    log_two = logs[2]
    worst_upper = None
    worst_cell = None
    left = endpoint_values(4, logs, log_two)
    for index in range(4, upper_grid):
        coefficients = cell_coefficients(index, a, b, c, root_two, log_two)
        right = endpoint_values(index + 1, logs, log_two)
        # In the cell J''(x) = -a/(4*x^(3/2)) - b/x^2. Use x >= index/4 >= 1.
        curvature_numerator = magnitude(coefficients[0]) * index + 16 * magnitude(coefficients[1])
        # The linear interpolation error is bounded by max |J''| times (1/4)^2/8.
        interpolation_bound = -((-curvature_numerator) // (128 * index**2))
        cell_upper = max(endpoint_upper(coefficients, left), endpoint_upper(coefficients, right))
        cell_upper += interpolation_bound
        if worst_upper is None or cell_upper > worst_upper:
            worst_upper, worst_cell = cell_upper, index
        left = right

    print(json.dumps({
        "range": [1, limit],
        "cell_count": upper_grid - 4,
        "grid_step": "1/4",
        "worst_cell_quarters": [worst_cell, worst_cell + 1],
        "upper_numerator": worst_upper,
        "denominator": SCALE,
    }, indent=2))
    assert worst_upper < 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=100_000)
    arguments = parser.parse_args()
    if arguments.limit < 2:
        parser.error("--limit must be at least 2")
    certify(arguments.limit)
