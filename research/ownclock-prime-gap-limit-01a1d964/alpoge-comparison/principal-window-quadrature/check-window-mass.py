"""Interval readback of the merged RobinFiniteMesh theorem on [2^16, 2^24]."""

from bisect import bisect_right
from fractions import Fraction
from math import isqrt

from mpmath import iv

iv.dps = 32
start = 2**16
stop = 2**24
mesh_scale_denominator = 512
sieve = bytearray(b"\x01") * (stop + 1)
sieve[0:2] = b"\x00\x00"
for p in range(2, isqrt(stop) + 1):
    if sieve[p]:
        sieve[p * p :: p] = bytes((stop - p * p) // p + 1)

higher = []
for p in range(2, isqrt(stop) + 1):
    if sieve[p]:
        power = p * p
        exponent = 2
        while power <= stop:
            higher.append((power, p, exponent))
            power *= p
            exponent += 1
higher.sort()
higher_values = [power for power, _, _ in higher]

def prime_powers(lo, hi):
    j = bisect_right(higher_values, lo)
    for n in range(lo + 1, hi + 1):
        if sieve[n]:
            yield n, n, 1
        if j < len(higher) and higher[j][0] == n:
            yield higher[j]
            j += 1

terms = 1024
harmonic = sum((iv.mpf(1) / n for n in range(1, terms + 1)), iv.mpf(0))
gamma_upper = harmonic - iv.ln(terms) - iv.mpf(1) / (2 * terms)
gamma_upper += iv.mpf(1) / (12 * terms**2)
gamma_lower = gamma_upper - iv.mpf(1) / (120 * terms**4)
gamma = iv.mpf([gamma_lower.a, gamma_upper.b])

def minimum_cells(a, b):
    target = ((b - a) * mesh_scale_denominator) ** 4
    lo = 0
    hi = (b - a) * mesh_scale_denominator
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**4 * a**3 >= target:
            hi = mid
        else:
            lo = mid
    assert hi**4 * a**3 >= target
    assert (hi - 1)**4 * a**3 < target
    return hi

def scalar_chord_average(a, b):
    if a >= 0 and b >= 0:
        return (a + b) / 2
    if a <= 0 and b <= 0:
        return iv.mpf(0)
    positive = max(a, b)
    return positive * positive / (2 * (max(a, b) - min(a, b)))

weighted = iv.mpf(0)
chebyshev = iv.mpf(0)
last_integer = 1

def readout(point):
    global weighted, chebyshev, last_integer
    cutoff = int(point)
    for n, p, exponent in prime_powers(last_integer, cutoff):
        chebyshev += iv.ln(p)
        weighted += iv.mpf(1) / (n * exponent)
    last_integer = cutoff
    x = iv.mpf(point.numerator) / point.denominator
    logarithm = iv.ln(x)
    coordinate = x * logarithm
    ramp = coordinate * (weighted - iv.ln(logarithm) - gamma) - chebyshev + x
    rho = logarithm / ((1 + logarithm) ** 2 * x * iv.sqrt(x))
    return coordinate, ramp, rho

point = Fraction(start)
left = readout(point)
total_lower = iv.mpf(0)
total_upper = iv.mpf(0)
mesh_cells = 0
blocks = 0
while point < stop:
    a = int(point)
    b = min(2 * a, stop)
    cells = minimum_cells(a, b)
    for i in range(1, cells + 1):
        right = readout(Fraction(a * cells + i * (b - a), cells))
        width = right[0] - left[0]
        lower = scalar_chord_average(left[1].a, right[1].a)
        upper = scalar_chord_average(left[1].b, right[1].b)
        assert width.a > 0
        # In the u-coordinate the density is decreasing for x >= e.
        total_lower += width * lower * right[2]
        total_upper += width * upper * left[2]
        left = right
    mesh_cells += cells
    blocks += 1
    point = Fraction(b)
    print("block", a, b, "cells", cells, flush=True)

error = iv.mpf(9 * blocks) / mesh_scale_denominator**2
mass = iv.mpf([(total_lower - error).a, (total_upper + error).b])
print("distinct samples", mesh_cells + 1)
print("total chord mass", iv.mpf([total_lower.a, total_upper.b]))
print("Lean mesh allowance", error)
print("original mass enclosure", mass)
assert mass.a > iv.mpf("0.026")
assert mass.b < iv.mpf("0.0275")
