# The transverse wrapped majority-edit bound

## Abstract

Threshold rank and cross-fiber overlap bound the ordered triples of both signs of edits.

**Theorem 1.1 (Joint loss for wrapped edits with a transverse shift).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrapped.wrapped_transverse25`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrapped.wrapped_transverse25` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let L contain at least 27 shifts, each of loss at most 24 on B, and let f be a minimum-total-loss independent family of four shifts in L. Use its maximum direction loss as the cap. Let C be the majority rounding in cosets of the span of f and assume every shift in L preserves C. If L has a shift outside that span and the two edit sizes are |X| = 56 + |Y|, their combined loss over L is at least 25(|L| − 25).

The majority edit budget and the cap-dependent charges restrict the two sorted positive fiber lists. The horizontal overlaps satisfy the rank bound for every pair of prefixes. The transverse overlaps satisfy both the per-shift bound from the top occupancies and the cross-fiber ordered-pair bound. These estimates give the partition overlap inequality its inputs.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrapped.wrapped_transverse25`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrappedCertificate](TwentyFiveWrappedCertificate.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFour](TwentyFour.md)
