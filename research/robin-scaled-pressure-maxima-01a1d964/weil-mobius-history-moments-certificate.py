"""Check the two signed history moments of the logarithmic Möbius mean."""

from fractions import Fraction
from math import factorial, isqrt
from pathlib import Path
from runpy import run_path

CUTOFF = 10_000
ENDPOINT = Fraction(93, 4)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def minus(x, y):
    return x[0] - y[1], x[1] - y[0]


def multiply(x, y):
    endpoints = [a * b for a in x for b in y]
    return min(endpoints), max(endpoints)


def point(x):
    return Fraction(x), Fraction(x)


def upper_exp(x, count):
    partial = sum(x**n / factorial(n) for n in range(count + 1))
    first_omitted = x**(count + 1) / factorial(count + 1)
    return partial + first_omitted / (1 - x / (count + 2))


def main():
    base = run_path(str(Path(__file__).with_name("weil-two-base-interval-certificate.py")))
    scale = base["SCALE"]
    mu = base["moebius_values"](CUTOFF)
    logs = base["log_intervals"](CUTOFF)
    cutoff_log = tuple(Fraction(endpoint, scale) for endpoint in logs[-1])
    exponential = point(100)
    moment_zero = point(-198)
    moment_one = minus(point(0), add(multiply(point(200), minus(cutoff_log, point(2))), point(4)))

    for n, coefficient in enumerate(mu[1:], 1):
        if not coefficient:
            continue
        log_n = tuple(Fraction(value, scale) for value in logs[n])
        scaled_root = isqrt(n * scale**2)
        root_n = Fraction(scaled_root, scale), Fraction(scaled_root + 1, scale)
        length = minus(cutoff_log, log_n)
        weighted_start = multiply(point(4), root_n)
        piece_zero = add(multiply(point(200), minus(length, point(2))), weighted_start)
        piece_one = minus(
            multiply(
                multiply(point(2), exponential),
                add(minus(multiply(cutoff_log, length), multiply(point(4), cutoff_log)),
                    add(multiply(point(2), log_n), point(8))),
            ),
            multiply(multiply(point(2), root_n), minus(point(8), multiply(point(2), log_n))),
        )
        moment_zero = add(moment_zero, multiply(point(Fraction(coefficient, n)), piece_zero))
        moment_one = add(moment_one, multiply(point(Fraction(coefficient, n)), piece_one))
        # Round every accumulation outward to keep the interval representation bounded.
        moment_zero = Fraction(base["floor_fraction"](moment_zero[0] * scale), scale), Fraction(base["ceil_fraction"](moment_zero[1] * scale), scale)
        moment_one = Fraction(base["floor_fraction"](moment_one[0] * scale), scale), Fraction(base["ceil_fraction"](moment_one[1] * scale), scale)

    assert moment_zero[1] < -Fraction(73, 100)
    assert moment_one[0] > -Fraction(2, 5)
    assert cutoff_log[0] > Fraction(46, 5)
    assert upper_exp(ENDPOINT / 2, 50) < 112_000
    def test_at(t, exp_bound):
        return Fraction(273, 400) * t + Fraction(9, 10) - Fraction(196, 57500) * exp_bound / t
    assert test_at(Fraction(46, 5), 100) > 0
    assert test_at(ENDPOINT, 112_000) > 0
    print("Weighted history moments:", moment_zero, moment_one)
    print("Positive endpoint comparison at t =", ENDPOINT, "with rational slack", test_at(ENDPOINT, 112_000))


if __name__ == "__main__":
    main()

