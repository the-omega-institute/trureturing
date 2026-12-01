"""Replay the rational comparisons in the Weil positivity proof."""

from fractions import Fraction as Q


def atanh_bounds(z, terms=32):
    """Bounds for atanh(z) when 0 < z < 1."""
    partial = sum(z ** (2 * k + 1) / (2 * k + 1) for k in range(terms))
    tail = z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return partial, partial + tail


def log_bounds(x):
    lower, upper = atanh_bounds((x - 1) / (x + 1))
    return 2 * lower, 2 * upper


log_two_lower = Q(69314, 100000)
log_two_upper = Q(69315, 100000)
log_three_lower = Q(5493, 5000)
log_three_upper = Q(1099, 1000)
pi_lower = Q(31415, 10000)
pi_upper = Q(31416, 10000)
log_pi_upper = Q(114474, 100000)

assert log_two_lower < log_bounds(Q(2))[0] < log_bounds(Q(2))[1] < log_two_upper
assert log_three_lower < log_bounds(Q(3))[0]
assert log_bounds(Q(3))[1] < log_three_upper < Q(11, 10)
assert log_bounds(pi_upper)[1] < log_pi_upper
assert log_bounds(Q(5))[1] < Q(161, 100)
assert log_bounds(Q(7))[1] < Q(1946, 1000)

harmonic_32 = sum(Q(1, k) for k in range(1, 33))
gamma_upper = Q(578, 1000)
assert harmonic_32 - 5 * log_two_lower - Q(1, 66) < gamma_upper

constant_lower = -Q(5373, 1000)
assert gamma_upper + pi_upper / 2 + 3 * log_two_upper + log_pi_upper < -constant_lower

first_frequency = Q(571, 100)
assert 2 * pi_lower / Q(11, 10) > first_frequency
assert 7 * first_frequency > Q(399, 10)
assert 64 * pi_lower / Q(11, 10) > 180


def multiplier_lower(frequency):
    """Rational lower bound from 32 terms and the integral of the decreasing tail."""
    partial = Q(0)
    for n in range(32):
        rate = Q(4 * n + 1, 2)
        partial += 2 * frequency**2 / (rate * (rate**2 + frequency**2))
    tail_ratio = (frequency / Q(129, 2)) ** 2
    tail_lower = atanh_bounds(tail_ratio / (2 + tail_ratio))[0]
    return constant_lower + partial + tail_lower


assert multiplier_lower(first_frequency) > -Q(1, 10)
assert multiplier_lower(2 * first_frequency) > Q(595, 1000)
assert multiplier_lower(Q(399, 10)) > Q(184, 100)
assert multiplier_lower(Q(180)) > Q(10, 3)

inverse_fourth_sum_upper = sum(Q(1, k**4) for k in range(2, 11)) + Q(1, 3000)
first_mode_ratio = Q(84, 1000)
assert (1 + 1 / (4 * first_frequency**2)) ** 2 * inverse_fourth_sum_upper < first_mode_ratio

prime_two_upper = Q(4902, 10000)
prime_three_upper = Q(127, 200)
prime_four_upper = Q(347, 1000)
prime_five_upper = Q(721, 1000)
prime_seven_upper = Q(736, 1000)
prime_eight_upper = Q(246, 1000)

root_2, root_3, root_5, root_7, root_8 = (
    Q(14142, 10000), Q(1732, 1000), Q(2236, 1000), Q(2645, 1000), Q(2828, 1000)
)
for root, radicand in ((root_2, 2), (root_3, 3), (root_5, 5), (root_7, 7), (root_8, 8)):
    assert 0 < root and root**2 < radicand
assert log_two_upper / root_2 < prime_two_upper
assert log_three_upper / root_3 < prime_three_upper
assert log_two_upper / 2 < prime_four_upper
assert Q(161, 100) / root_5 < prime_five_upper
assert Q(1946, 1000) / root_7 < prime_seven_upper
assert log_two_upper / root_8 < prime_eight_upper

gamma_floor = (Q(595, 1000) - first_mode_ratio / 10) / (1 + first_mode_ratio)
one_prime_floor = gamma_floor - prime_two_upper
assert one_prime_floor > Q(1, 20)
relative_overlap = (Q(11, 10) - log_three_lower) / Q(11, 10)
assert relative_overlap == Q(7, 5500)
low_cost = prime_three_upper * Q(41, 20) * 24 * relative_overlap
high_cost = prime_three_upper * Q(41, 21)
assert high_cost < Q(184, 100) - Q(595, 1000)
assert one_prime_floor - low_cost > Q(1, 100)

one_shift_per_prime = sum((
    prime_two_upper, prime_three_upper, prime_four_upper, prime_five_upper,
    prime_seven_upper, prime_eight_upper,
))
assert max(one_shift_per_prime, 2 * prime_two_upper + prime_three_upper + prime_four_upper) < Q(16, 5)
assert Q(10, 3) - Q(16, 5) == Q(2, 15)

print("Exact rational comparisons verified for all three Weil positivity estimates.")
