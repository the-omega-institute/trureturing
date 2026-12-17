# Equal-height interval divisions

## Abstract

A continuous interval function that vanishes on the diagonal and is monotone under interval inclusion admits an ordered equal-height division.

**Theorem 1.1 (Equal-height division for an interval function).**

Lean statement: `D5/S3/Analysis/IntervalDivision/EqualHeight.exists_division_of_intervalFunction`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalDivision/EqualHeight.exists_division_of_intervalFunction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Romain Bourneuf, Alex Crane, Dylan McKellips, Blair D. Sullivan, and Stéphan Thomassé (2026). *Clique Aggregation in Hereditary Graph Classes*. DOI: [10.48550/arXiv.2612.27179](https://doi.org/10.48550/arXiv.2612.27179). URL: <https://arxiv.org/abs/2612.27179v1>.

*Commentary.*

Let N be a nonnegative real number and p a positive integer. Let f be continuous on the square over [0,N], vanish on every diagonal segment, and be nondecreasing under inclusion of ordered subintervals. There are points x indexed by natural numbers in [0,N] with x(0)=0 and x(p)=N. For i<p the points satisfy x(i)≤x(i+1), and every value f(x(i),x(i+1)) equals f(x(0),x(1)).

The full antisymmetry assumption in the published Lemma 47 implies the diagonal-zero premise used here. Add a positive multiple of the interval length to obtain strict increase at a fixed left endpoint. The clamped endpoint that reaches a given height, or reaches N first, is unique and continuous. Repeated endpoint selection and the intermediate-value theorem give a division for each positive perturbation. Compactness gives the division at zero perturbation. [Source](https://arxiv.org/html/2612.27179v1#Thmtheorem47)

## References

- Truth anchor: `D5/S3/Analysis/IntervalDivision/EqualHeight.exists_division_of_intervalFunction`
