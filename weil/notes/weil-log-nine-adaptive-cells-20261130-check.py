"""Check the rational constants for the 28-cell half-interval Weil bound."""

from fractions import Fraction
from pathlib import Path
from runpy import run_path


certificate = (
    Path(__file__).resolve().parent
    / "robin-scaled-pressure-maxima-01a1d964"
    / ".sshx-20261130-followup"
    / "6b0d6f7077b95f5a8ab012b5"
    / "attempt-1"
    / "verify_constants.py"
)
rules = run_path(str(certificate))

w2, w3, w4, w5, w7, w8 = tuple(
    rules[f"prime_{name}_upper"]
    for name in ("two", "three", "four", "five", "seven", "eight")
)
endpoints = [Fraction(1), Fraction(9, 8), Fraction(9, 7),
             Fraction(9, 5), Fraction(2), Fraction(9, 4), Fraction(3)]
counts = [7, 6, 7, 2, 2, 4]
frequencies = [185, 140, 65, 55, 52, 42]
row_bounds = [
    w2 + w3 + w4 + w5 + w7 + w8,
    w2 + w3 + w4 + w5 + w7,
    w2 + w3 + w4 + w5,
    w2 + w3 + w4,
    2 * w2 + w3 + w4,
    2 * w2 + w3,
]
for index, (count, frequency, row) in enumerate(zip(counts, frequencies, row_bounds)):
    upper_length = rules["log_bounds"](endpoints[index + 1] / endpoints[index])[1]
    assert rules["pi_lower"] * count > frequency * upper_length
    assert rules["multiplier_lower"](Fraction(frequency)) - row > Fraction(2, 15)
assert sum(counts) == 28
print("The six local multiplier gaps all exceed 2/15 for 28 cells per half.")
