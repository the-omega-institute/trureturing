# Counting parking functions at adjacent cutoffs

## Abstract

Counts of parking functions with bounded displacement determine the counts at each adjacent bound.

The cutoff bounds the displacement of each arrival. Every preference and final space belongs to the given street. The empty street has one preference list.

**Theorem 1.1 (Either adjacent cutoff determines the other).**

Lean statement: `D5/S3/Combinatorics/Parking/IntervalParkingAdjacentCutoffs.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Parking/IntervalParkingAdjacentCutoffs.result` (`✓ std3`). ∎

*Resolves.* `Problems/interval-parking-adjacent-cutoffs` (proved) by `D5/S3/Combinatorics/Parking/IntervalParkingAdjacentCutoffs.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"interval-parking-adjacent-cutoffs","declaration_gid":"D5/S3/Combinatorics/Parking/IntervalParkingAdjacentCutoffs.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Kyle Celano, Jennifer Elder, Kimberly P. Hadaway, Pamela E. Harris, Jeremy L. Martin, Amanda Priestley, and Gabe Udell (2025). *ℓ-Interval Parking Functions: Foata invariance, statistic generating functions, and ciphers*. DOI: [10.48550/arXiv.2507.07243](https://doi.org/10.48550/arXiv.2507.07243). URL: <https://arxiv.org/abs/2507.07243v2>.

*Commentary.*

The final car parks at the vacancy between two successful smaller words. An arrival mask chooses positions for the left word, and the right word is shifted by the vacancy coordinate. The last preference can use any position at or before the vacancy within the displacement bound. The two inverse maps give the exact count.

Encode each sequence by its exponential generating series. The last-car split gives a quadratic differential equation for that series. Taking the reciprocal makes the equation linear. The low coefficients agree at adjacent cutoffs, so the correction polynomial can be computed from either input series.

Subtract the two reciprocal equations. The difference has constant coefficient zero, and each higher coefficient is determined successively. Add the difference to the reciprocal at the lower cutoff, or subtract it from the reciprocal at the higher cutoff. Inverting recovers the desired counting series.

## References

- Truth anchor: `D5/S3/Combinatorics/Parking/IntervalParkingAdjacentCutoffs.result`
- Dependency: [D5/S3/Combinatorics/Parking/IntervalParkingSplit](IntervalParkingSplit.md)
