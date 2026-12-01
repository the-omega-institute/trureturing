"""Verify the signed Chebyshev integral from x to 2*x on a real interval."""

import argparse
import json
from math import isqrt
from pathlib import Path
from runpy import run_path


arithmetic = run_path(str(Path(__file__).with_name("weil-dyadic-increment-certificate.py")))
scale = arithmetic["SCALE"]
add = arithmetic["add"]
subtract = arithmetic["subtract"]
multiply = arithmetic["multiply"]
times = arithmetic["times"]
floor_div_interval = arithmetic["floor_div_interval"]
log_partial = arithmetic["BASE"]["log_partial"]
log_tail = arithmetic["BASE"]["LOG_TAIL"]
floor_fraction = arithmetic["BASE"]["floor_fraction"]
ceil_fraction = arithmetic["BASE"]["ceil_fraction"]


def mangoldt_intervals(limit):
    """Use an Eratosthenes sieve and enclose the weight at every prime power."""
    prime = bytearray(b"\1") * (limit + 1)
    weights = [(0, 0)] * (limit + 1)
    log_two = log_partial(2, 1)
    for p in range(2, limit + 1):
        if not prime[p]:
            continue
        if p * p <= limit:
            prime[p * p:limit + 1:p] = bytes((limit - p * p) // p + 1)
        exponent = p.bit_length() - 1
        low = exponent * log_two + log_partial(p, 2**exponent)
        high = low + (exponent + 1) * log_tail
        interval = floor_fraction(scale * low), ceil_fraction(scale * high)
        power = p
        while power <= limit:
            weights[power] = interval
            power *= p
    return weights


def root_interval(numerator, denominator=1):
    low = isqrt(numerator * scale**2 // denominator)
    return low, low + 1


def inverse_interval(value):
    low, high = value
    assert low > 0
    return scale**2 // high, -((-scale**2) // low)


def prefixes(weights):
    psi = [(0, 0)]
    weighted = [(0, 0)]
    for n, weight in enumerate(weights):
        if n == 0:
            continue
        psi.append(add(psi[-1], weight))
        contribution = (0, 0)
        if weight != (0, 0):
            contribution = multiply(weight, inverse_interval(root_interval(n)))
        weighted.append(add(weighted[-1], contribution))
    return psi, weighted


def endpoint_value(index, psi, weighted):
    """Evaluate the formula at x=index/2 using directed integer bounds."""
    root_x = root_interval(index, 2)
    root_twice_x = root_interval(index)
    left = multiply(psi[index // 2], inverse_interval(root_x))
    right = multiply(psi[index], inverse_interval(root_twice_x))
    interval_weight = subtract(weighted[index], weighted[index // 2])
    return times(
        add(subtract(left, right), add(interval_weight, subtract(root_x, root_twice_x))),
        2,
    )


def certify(first, last):
    weights = mangoldt_intervals(2 * last)
    psi, weighted = prefixes(weights)
    # The derivative times x**(3/2) decreases between upward jumps.
    # Upward jumps occur only when 2*x is an odd prime power. At x a power
    # of two, both jumps coincide and the combined jump is negative.
    endpoints = {2 * first, 2 * last}
    endpoints.update(index for index in range(2 * first + 1, 2 * last, 2)
                     if weights[index][0] > 0)
    minimum, index = min(
        (endpoint_value(index, psi, weighted)[0], index)
        for index in endpoints
    )
    assert 100 * minimum > -11 * scale
    print(json.dumps({
        "range": [first, last],
        "checked_endpoints": len(endpoints),
        "minimum_endpoint_index_over_two": index,
        "lower_numerator": minimum,
        "lower_denominator": scale,
        "target": "-11/100",
    }, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=125)
    parser.add_argument("--last", type=int, default=100_000)
    arguments = parser.parse_args()
    if arguments.first < 1 or arguments.last < arguments.first:
        parser.error("the range must satisfy 1 <= first <= last")
    certify(arguments.first, arguments.last)
