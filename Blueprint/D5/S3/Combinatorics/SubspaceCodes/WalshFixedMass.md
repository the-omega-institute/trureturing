# Exact Walsh shift repair at a prescribed total

## Abstract

Exact Walsh shift repair at a prescribed total

**Theorem 1.1 (A mass-matching clamp contains every same-total shift window).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/WalshFixedMass.exact_fixed_mass_window`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/WalshFixedMass.exact_fixed_mass_window` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary finite coordinate bounds, clamp one common level to each interval and choose the level to realize the prescribed sum. Above that level the upper positive part is minimized coordinatewise. Below it the lower positive part is minimized, and equality of sums cancels the linear term. Finite exchange then turns the comparison into simultaneous upper and lower subset-sum bounds for every rank.

**Theorem 1.2 (An actual signed shift test for a floor and repair radius).**

Lean statement: `D5/S3/Combinatorics/SubspaceCodes/WalshFixedMass.exact_fixed_mass_radius`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SubspaceCodes/WalshFixedMass.exact_fixed_mass_radius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With a retained floor and a prescribed maximum-coordinate repair radius, a single feasible vector realizes every rank and shift that any same-total repair can realize. This is an if-and-only-if test for the central signed plateau; it does not claim a physical model imposes a fixed total or characterize every mechanism by which a Walsh bound can be sharp.

## References

- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/WalshFixedMass.exact_fixed_mass_radius`
- Truth anchor: `D5/S3/Combinatorics/SubspaceCodes/WalshFixedMass.exact_fixed_mass_window`
