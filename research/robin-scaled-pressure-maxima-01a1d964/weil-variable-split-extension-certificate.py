"""Verify the variable-split extension of the two factorial kernels."""

from runpy import run_path
from pathlib import Path


def main():
    base = run_path(str(Path(__file__).with_name("weil-two-base-interval-certificate.py")))
    start = base["END"]
    end = 4 * start // 3
    recursive_end = 3 * start // 2
    intervals = base["derivative_numerator_intervals"](
        base["moebius_values"](recursive_end),
        base["log_intervals"](recursive_end + 1),
        recursive_end,
        equal_mix=True,
    )

    def lower(n):
        return intervals[n - 1][0]

    def head_lower(n):
        return 1000 * lower(n) + 707 * lower(n // 2)

    def scaled_lower(n):
        earlier_cells = range(2 * n // 3, (2 * n + 1) // 3 + 1)
        earlier = min(lower(cell) for cell in earlier_cells)
        # Rational lower bounds for 1/sqrt(2), sqrt(3)/2, and sqrt(3/2).
        return head_lower(n) + min(866 * lower(n // 3), 1224 * earlier)

    assert 2 * 707**2 < 1000**2
    assert 4 * 866**2 < 3 * 1000**2
    assert 2 * 1224**2 < 3 * 1000**2
    assert all(lower(n) > 0 for n in range(1, start))
    minimum, cell = min((scaled_lower(n), n) for n in range(start, end))
    assert minimum > 0
    print(f"Exact variable split through {end}")
    print(f"Minimum lower bound in units of 1/(1000*SCALE^2): {minimum} (cell {cell})")

    def recursive_lower(n):
        if n < end:
            return 1000 * scaled_lower(n)
        prior_cells = range(3 * n // 4, (3 * n + 2) // 4 + 1)
        prior = min(head_lower(cell) for cell in prior_cells)
        return 1000 * scaled_lower(n) - max(0, -1155 * prior)

    assert 3 * 1155**2 > 4 * 1000**2
    minimum, cell = min((recursive_lower(n), n) for n in range(start, recursive_end))
    assert minimum > 0
    print(f"Exact recursively corrected split through {recursive_end}")
    print(f"Minimum lower bound in units of 1/(1000000*SCALE^2): {minimum} (cell {cell})")


if __name__ == "__main__":
    main()
