# The finite gap product

## Abstract

Zero-depth compensation for a finite family of gaps

**Theorem 1.1 (The compensated half-line limit).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/NymanMultipleGapCompensation.zero_depth_multiple_gap_compensation`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/NymanMultipleGapCompensation.zero_depth_multiple_gap_compensation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Carl de Boor (2005). *Divided Differences*. URL: <https://arxiv.org/abs/math/0502036>.

*Commentary.*

Fix k, put n = k+3, and let L ≥ 1 be the number of gaps. Multiply the Taylor remainder of (1+s) to the power −n at s = u² after L terms by (−1)^L and by the product of the inverse gap quadratics. Integrate over u > 0 and multiply by 4/π. Let the parameter approach zero from the right and require each gap to tend to zero. The result tends to twice the sum over j = 0 through n−1 of the binomial coefficient choosing L−1 from n+L−2−j times the central binomial coefficient at j divided by 4^j.

Set v = 1/(1+s). The signed remainder is s^L times a positive sum of powers v^(j+1) with coefficients choosing L−1 from n+L−2−j. Pascal’s identity and a finite telescoping sum propagate this formula from L to L+1. The s^L factor pairs one u² with each gap quadratic. The resulting product lies in [0,1] and tends to one for each u > 0. The positive inverse-quadratic sum is integrable and gives a common bound and the stated coefficient through its moments.

The result concerns a fixed finite number of gaps at zero evaluation depth. The gap coordinates may coincide or approach zero at unrelated rates. For an interpolation interpretation, the nodes must satisfy the distinctness or confluence conditions of the chosen divided difference.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/NymanMultipleGapCompensation.zero_depth_multiple_gap_compensation`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanZeroDepthResolventCorrection](NymanZeroDepthResolventCorrection.md)
