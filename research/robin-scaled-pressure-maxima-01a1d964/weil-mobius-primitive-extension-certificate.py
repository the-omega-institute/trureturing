"""Certify the one-sided finite Möbius sum on every integer in the extension interval."""

from math import isqrt
from pathlib import Path
from runpy import run_path


KNOWN_THROUGH = 40_792
VERIFY_THROUGH = 262_144


def main():
    source = Path(__file__).with_name("weil-two-base-interval-certificate.py")
    tools = run_path(str(source))
    scale = tools["SCALE"]
    moebius = tools["moebius_values"](VERIFY_THROUGH)
    log_partial = tools["log_partial"]
    log_two = log_partial(2, 1)
    tail_bound = tools["LOG_TAIL"]
    floor = tools["floor_fraction"]
    ceil = tools["ceil_fraction"]

    harmonic_lower = 0
    a_lower = a_upper = c_lower = c_upper = 0
    best = None

    for n in range(1, VERIFY_THROUGH + 1):
        coefficient = moebius[n]
        exponent = n.bit_length() - 1
        logarithm = exponent * log_two + log_partial(n, 2**exponent)
        log_lower = floor(logarithm * scale)
        log_upper = ceil((logarithm + (exponent + 1) * tail_bound) * scale)
        root = isqrt(n * scale**2)
        inv_lower = scale**2 // (root + 1)
        inv_upper = -((-scale**2) // root)
        harmonic_lower += coefficient * scale // n

        if coefficient > 0:
            a_lower += inv_lower
            a_upper += inv_upper
            c_lower += (inv_lower * log_lower) // scale
            c_upper -= (-inv_upper * log_upper) // scale
        elif coefficient < 0:
            a_lower -= inv_upper
            a_upper -= inv_lower
            c_lower += (-inv_upper * log_upper) // scale
            c_upper -= (inv_lower * log_lower) // scale

        if n < KNOWN_THROUGH:
            continue
        numerator_upper = max(
            a_upper * (4 * scale + log_lower),
            a_upper * (4 * scale + log_upper),
        ) - c_lower * scale
        quotient_upper = max(numerator_upper * inv_lower, numerator_upper * inv_upper)
        # |dL/dx| <= 4/x; subtract the full-cell change before certifying.
        lower = 4 * harmonic_lower + (-quotient_upper) // (scale**2) + (-4 * scale) // n
        if best is None or lower < best[0]:
            best = (lower, n)
        assert lower > 0, (n, lower)
    print(f"Positive on every real x in [{KNOWN_THROUGH}, {VERIFY_THROUGH}]")
    print(f"Certified lower bound {best[0]}/{scale} at integer cell {best[1]}")


if __name__ == "__main__":
    main()

