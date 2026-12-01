"""Directed integer bounds for the centered fourfold Chebyshev average."""

import argparse
import json
from bisect import bisect_right
from math import comb
from pathlib import Path
from runpy import run_path


ARITHMETIC = run_path(str(Path(__file__).with_name("robin-fixed-ratio-certificate.py")))
SCALE = ARITHMETIC["scale"]
ADD = ARITHMETIC["add"]
SUB = ARITHMETIC["subtract"]
MUL = ARITHMETIC["multiply"]
TIMES = ARITHMETIC["times"]
DIV = ARITHMETIC["floor_div_interval"]
SQRT = ARITHMETIC["root_interval"]
INV = ARITHMETIC["inverse_interval"]
ZERO = (0, 0)
ONE = (SCALE, SCALE)


def divide(value, denominator):
    return DIV(value[0], value[1], denominator)


def log_in_base_octave(numerator, denominator):
    """Bound log(numerator/denominator), where 1 <= the ratio <= 2."""
    assert denominator <= numerator <= 2 * denominator
    x = DIV(SCALE * (numerator - denominator),
            SCALE * (numerator - denominator), numerator + denominator)
    square = MUL(x, x)
    term = x
    total = ZERO
    for k in range(22):
        total = ADD(total, divide(term, 2 * k + 1))
        term = MUL(term, square)
    # 2*(1/3)^45 / (45*(1-1/9)) < 10^-18.
    assert 18 * SCALE < 45 * 8 * 3**45
    lower, upper = TIMES(total, 2)
    return lower, upper + 1


LOG_TWO = log_in_base_octave(2, 1)


def log_interval(numerator, denominator=1):
    exponent = numerator.bit_length() - denominator.bit_length()
    if numerator < denominator * 2**exponent:
        exponent -= 1
    assert exponent >= 0
    return ADD(TIMES(LOG_TWO, exponent),
               log_in_base_octave(numerator, denominator * 2**exponent))


def prime_power_events(limit):
    "Return nonzero Mangoldt terms with directed log intervals."
    possible_prime = bytearray(b"\1") * (limit + 1)
    events = {}
    for prime in range(2, limit + 1):
        if not possible_prime[prime]:
            continue
        if prime * prime <= limit:
            possible_prime[prime * prime:limit + 1:prime] = bytes((limit - prime * prime) // prime + 1)
        weight = log_interval(prime)
        prime_power = prime
        while prime_power <= limit:
            events[prime_power] = weight
            prime_power *= prime
    return sorted(events.items())


def prefix_moments(events):
    indices = [0]
    values = [(ZERO,) * 5]
    for n, mangoldt in events:
        term = MUL(mangoldt, INV(SQRT(n)))
        logarithm = log_interval(n)
        moments = [mangoldt]
        for _ in range(4):
            moments.append(term)
            term = MUL(term, logarithm)
        indices.append(n)
        values.append(tuple(ADD(a, b) for a, b in zip(values[-1], moments)))
    return indices, values


def f_value(root, psi):
    return SUB(MUL(psi, INV(root)), root)


def maximum_f_norm(first, last, indices, values):
    """f decreases between jumps, and we enclose both limits at each jump."""
    first_event = bisect_right(indices, first)
    last_event = bisect_right(indices, last)
    bounds = [f_value(SQRT(first), values[first_event - 1][0]),
              f_value(SQRT(last), values[last_event - 1][0])]
    for k in range(first_event, last_event):
        root = SQRT(indices[k])
        bounds.append(f_value(root, values[k - 1][0]))
        bounds.append(f_value(root, values[k][0]))
    return max(max(abs(lower), abs(upper)) for lower, upper in bounds)


def primitive(x_numer, x_denom, log_x, indices, values):
    """The fourth primitive of e^(-t/2)*psi(e^t) - e^(t/2), at t=log x."""
    psi, b0, b1, b2, b3 = values[bisect_right(indices, x_numer // x_denom) - 1]
    root_x = SQRT(x_numer, x_denom)
    x2 = MUL(log_x, log_x)
    x3 = MUL(x2, log_x)
    moment1 = SUB(MUL(log_x, b0), b1)
    moment2 = ADD(SUB(MUL(x2, b0), TIMES(MUL(log_x, b1), 2)), b2)
    moment3 = SUB(ADD(SUB(MUL(x3, b0), TIMES(MUL(x2, b1), 3)),
                      TIMES(MUL(log_x, b2), 3)), b3)
    series = ADD(SUB(divide(moment3, 48), divide(moment2, 8)), divide(moment1, 2))
    return TIMES(ADD(SUB(SUB(MUL(psi, INV(root_x)), b0), root_x), series), 16)


def positive_power(value, exponent):
    answer = ONE
    for _ in range(exponent):
        answer = MUL(answer, value)
    return answer


def evaluate(x_numer, x_denom, indices, values, inverse_width4, elementary):
    total = ZERO
    log_x = log_interval(x_numer, x_denom)
    for index in range(5):
        value = primitive(x_numer * 2**index, x_denom,
                          ADD(log_x, TIMES(LOG_TWO, index)), indices, values)
        total = ADD(total, TIMES(value, (-1)**index * comb(4, index)))
    correction = MUL(elementary, INV(SQRT(x_numer, x_denom)))
    return ADD(MUL(total, inverse_width4), correction)


def dyadic_mesh(first, last, subdivisions):
    yield first, 1
    for exponent in range(first.bit_length() - 1, last.bit_length()):
        octave = 2**exponent
        lower = max(subdivisions, (first * subdivisions) // octave + 1)
        upper = min(2 * subdivisions - 1, (last * subdivisions - 1) // octave)
        for point in range(lower, upper + 1):
            yield point * octave, subdivisions
    if first < last:
        yield last, 1


def certify(first, last):
    events = prime_power_events(16 * last)
    indices, values = prefix_moments(events)
    f_norm = maximum_f_norm(first, 16 * last, indices, values)
    # h > 2/3, log(2π) < 2, and the average of exp(-v/2) is <= 1.
    assert LOG_TWO[0] * 3 > 2 * SCALE
    derivative_bound = 3 * f_norm + SCALE
    subdivisions = 1 << ((1000 * derivative_bound + SCALE - 1) // SCALE).bit_length()
    interpolation = -((-derivative_bound) // subdivisions)
    inverse_width4 = positive_power(INV(LOG_TWO), 4)
    # The classical rational bounds 3.14159 < π < 3.14160 suffice here.
    logarithmic_constant = (log_interval(628318, 100000)[0],
                            log_interval(628320, 100000)[1])
    assert logarithmic_constant[1] < 2 * SCALE
    mean_decay = MUL(TIMES(SUB(ONE, INV(SQRT(2))), 2), INV(LOG_TWO))
    elementary = MUL(logarithmic_constant, positive_power(mean_decay, 4))
    least = None
    greatest = None
    count = 0
    for numerator, denominator in dyadic_mesh(first, last, subdivisions):
        lower, upper = evaluate(numerator, denominator, indices, values, inverse_width4, elementary)
        if least is None or lower < least:
            least = lower
        if greatest is None or upper > greatest:
            greatest = upper
        count += 1
    lower = least - interpolation
    upper = greatest + interpolation
    assert 250 * lower > -SCALE
    print(json.dumps({
        "range": [first, last],
        "mesh_points": count,
        "subdivisions_per_octave": subdivisions,
        "prime_powers": len(events),
        "interval_numerators": [lower, upper],
        "denominator": SCALE,
        "target": "-1/250",
    }, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=125)
    parser.add_argument("--last", type=int, default=5000)
    arguments = parser.parse_args()
    if not 2 <= arguments.first <= arguments.last:
        parser.error("the range must satisfy 2 <= first <= last")
    certify(arguments.first, arguments.last)
