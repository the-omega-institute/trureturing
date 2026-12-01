from fractions import Fraction
from math import isqrt

from mpmath import iv

iv.dps = 30
left = Fraction(205, 8) ** 4
peak = Fraction(453055)
right = Fraction(213, 8) ** 4
limit = int(right)

sieve = bytearray(b"\x01") * (limit + 1)
sieve[0:2] = b"\x00\x00"
for prime in range(2, isqrt(limit) + 1):
    if sieve[prime]:
        start = prime * prime
        sieve[start::prime] = bytes((limit - start) // prime + 1)

powers = []
for prime, is_prime in enumerate(sieve):
    if is_prime:
        exponent = 1
        power = prime
        while power <= limit:
            powers.append((power, prime, exponent))
            power *= prime
            exponent += 1
powers.sort()
assert all(a[0] < b[0] for a, b in zip(powers, powers[1:]))

# The integral remainder for harmonic-number Euler–Maclaurin has the sign
# of the first omitted term and smaller absolute value.
terms = 128
harmonic = sum((iv.mpf(1) / n for n in range(1, terms + 1)), iv.mpf(0))
gamma_upper = harmonic - iv.ln(terms) - iv.mpf(1) / (2 * terms)
gamma_upper += iv.mpf(1) / (12 * terms**2)
gamma_lower = gamma_upper - iv.mpf(1) / (120 * terms**4)
gamma = iv.mpf([gamma_lower.a, gamma_upper.b])

cursor = 0
chebyshev = iv.mpf(0)
weighted = iv.mpf(0)
expected_signs = (-1, 1, -1)
for point, sign in zip((left, peak, right), expected_signs):
    while cursor < len(powers) and powers[cursor][0] <= int(point):
        power, prime, exponent = powers[cursor]
        chebyshev += iv.ln(prime)
        weighted += iv.mpf(1) / (power * exponent)
        cursor += 1
    x = iv.mpf(point.numerator) / point.denominator
    log_x = iv.ln(x)
    ramp = x * log_x * (weighted - iv.ln(log_x) - gamma) - chebyshev + x
    assert ramp.b < 0 if sign < 0 else ramp.a > 0
    print(point, cursor, ramp)
