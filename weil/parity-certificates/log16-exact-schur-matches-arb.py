"""Join the rational step-weight check to the cap of the completed Arb certificate."""

import importlib.util
from fractions import Fraction
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).parent
SCALE = 2**900
LOG_SCALE = SCALE**2
LOG_TERMS = 2400
ARBITRARY_PRECISION_CAP = Fraction(
    331014143159202961130678568539314984293276239209852596255972799590699019059640954121222408910612694998174171235278733075793026796414414373201379011284783605158383730373772748657280233901495620952424879462432509160058350449,
    2**734,
)


def load_script(filename):
    path = ROOT / filename
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def ceil_div(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def weight_bounds(n, p):
    a, b = p - 1, p + 1
    numerator_power, denominator_power = a, b
    lower_log = 0
    for j in range(LOG_TERMS):
        lower_log += 2 * LOG_SCALE * numerator_power // ((2 * j + 1) * denominator_power)
        numerator_power *= a * a
        denominator_power *= b * b
    remainder = ceil_div(
        2 * LOG_SCALE * numerator_power * b * b,
        denominator_power * (b * b - a * a),
    )
    upper_log = lower_log + LOG_TERMS + remainder
    sqrt_floor = isqrt(n * SCALE**2)
    lower = lower_log // (sqrt_floor + 1)
    upper = ceil_div(upper_log, sqrt_floor)
    return lower, upper


def main():
    arb_checker = load_script("weil-parity-weighted-schur-20261201.py")
    arb_checker.ctx.prec = 736
    arb_checker.ctx.threads = 1
    shifts = arb_checker.prime_powers(16)
    weights = [arb_checker.arb(p).log() / arb_checker.arb(n).sqrt() for n, p in shifts]
    cap, cells = arb_checker.prime_norm_upper(16, shifts, weights, 6)
    mantissa, exponent = map(int, cap.man_exp())
    assert cells == 4672
    assert mantissa * Fraction(2)**exponent == ARBITRARY_PRECISION_CAP

    rational_checker = load_script("log16-rational-schur-replay.py")
    rational_checker.SCALE = SCALE
    rational_checker.CAP = ARBITRARY_PRECISION_CAP
    rational_checker.weight_bounds = weight_bounds
    rational_checker.main()


if __name__ == "__main__":
    main()
