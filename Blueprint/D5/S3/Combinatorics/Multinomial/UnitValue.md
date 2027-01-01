# When a multinomial coefficient equals one

## Abstract

The unit-value criterion for natural-list multinomial coefficients.

Let l be any finite list of natural numbers. Let M(l) be its list multinomial coefficient, counting each position separately, and let c(l) be the length of the list obtained by removing its zero entries. Empty lists, repeated entries and any number of zero entries are included.

**Theorem 1.1 (Complete unit-value criterion).**

$$\forall l \in \operatorname{List}\left(\mathbb {N}\right),\; M(l)=1\iff c(l)\leq1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Multinomial/UnitValue.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equivalence holds for every finite natural list. Removing its head splits the multinomial into a binomial coefficient and the tail multinomial. The binomial equals one exactly at its two endpoints. A positive head therefore requires every remaining entry to be zero, whereas a zero head leaves the tail criterion unchanged. Applying this result to a decimal digit list gives Stefano Spezia's unit-value criterion in OEIS A384955, revision 23 of June 15, 2025. This does not classify fixed points of the digit-multinomial function.

## References

- Truth anchor: `D5/S3/Combinatorics/Multinomial/UnitValue.result`
