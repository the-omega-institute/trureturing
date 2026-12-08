# Partition charges and overlap bounds for transverse wrapped edits

## Abstract

The numerical overlap bound combines fiber charges with horizontal and transverse limits.

**Theorem 1.1 (The basis loss pays for both signs of edits).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrappedCertificate.cap_edit_budget25`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrappedCertificate.cap_edit_budget25` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Given four independent shifts of loss at most c, the sum of the cap-dependent fiber charges for both differences between B and its majority rounding is at most the total of the four losses. At c = 24, both sign fibers have at most 40 points and the wrapped charge agrees pointwise with the earlier rank-four profile on those occupancies. At other caps the charge is the earlier cap-dependent profile.

**Theorem 1.2 (The partition overlap inequality).**

Lean statement: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrappedCertificate.wrapped_transverse_numeric25`

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrappedCertificate.wrapped_transverse_numeric25` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson and Ananthakrishnan Ravi (2026). *The additive triple spectrum in F_3^n*. DOI: [10.48550/arXiv.2611.37848](https://doi.org/10.48550/arXiv.2611.37848). URL: <https://arxiv.org/abs/2611.37848v1>.

*Commentary.*

Let a and b be descending lists of positive occupancies at most 40. Let c lie between 14 and 24. Assume the mass of a exceeds that of b by 56, their joint partition charge is at most 4c, and the sum of their top-three spreads is at most 24. If h ≥ 4, k ≥ 1 and h + k ≥ 27, the horizontal cap plus the smaller of the k-shift transverse bound and the cross-fiber ordered-pair count is at most (sum(a) + sum(b) − 25)(h + k) + 625.

The horizontal cap is the minimum of the per-fiber baseline and the rank bounds over all pairs of list prefixes. The transverse cap per shift subtracts the larger of c and the joint top-three spread from the total mass. The finite check uses the bounded partition generator with the wrapped charge and the shared affine breakpoint lemma with offset 625. When h + k is at least 81, the total ordered-pair bound supplies the estimate.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrappedCertificate.cap_edit_budget25`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFiveWrappedCertificate.wrapped_transverse_numeric25`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentyFourPartition](TwentyFourPartition.md)
