# Values of a marginal reading

## Abstract

The set of values of a marginal reading of at least one unit-quaternion cell is the closed interval from its least flip value to one.

**Theorem 1.1 (The values fill an interval).**

$$1 \le N \implies \operatorname{IsMarginalReading}(\kappa) \implies\ \{\kappa(x,y) \mid x, y:\operatorname{Fin} N \to \operatorname{unitary}(\mathbb{H})\} = [\min_{A \subseteq \operatorname{Fin} N} \kappa(1,\operatorname{signFlip}(A)), 1]$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRange.range_eq_Icc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For at least one cell, the set of all values kappa(x, y) of a marginal reading kappa, over all pairs of configurations, is exactly the closed interval from the least flip value m, the least of the 2^N values kappa(1, signFlip(A)), to 1.

The hypothesis N >= 1 is needed. For N = 0 there is one configuration, the marginal condition is empty, and a marginal reading is any nonnegative constant c. Its set of values is {c}, and both ends of the set of values coincide with c, so the interval from c to 1 is wrong for every c other than 1.

Every configuration reads against itself as 1, by the marginal condition in one cell, so the two-point Gram form with coefficients 1 and -1 gives kappa(x, y) <= 1. The least value m comes from the least-value theorem of the marginal reading module. The reading is continuous, being a finite sum of products of continuous single-cell readings, and the space of pairs of configurations is connected, so by the intermediate value theorem every value between m and 1 is attained.

Example, checked by hand and not part of the formal statement: for two cells and the family of readings k_1 k_2 + eps (1 - k_1)(1 - k_2) with -1 <= eps <= 1, the flip values are 1, 0, 0 and eps, so the least flip value is min(0, eps) and the values are the interval from min(0, eps) to 1.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Products/MarginalReadingRange.range_eq_Icc`
- Dependency: [D5/S3/Quantum/AURICOmega/Products/MarginalReading](MarginalReading.md)
