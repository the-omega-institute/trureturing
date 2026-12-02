# Separated cells and exterior energy

## Abstract

Separated support cells give a radial energy floor independent of their number and diameter.

**Theorem 1.1 (A uniform lower bound from cell separation).**

$$\forall k \in \operatorname{NNReal}\left(\right) \to \operatorname{ENNReal}\left(\right), C \in \operatorname{Finset}\left(\operatorname{Real}\left(\right)\right), h \in \operatorname{Real}\left(\right), e \in \operatorname{Real}\left(\right), f \in \operatorname{Real}\left(\right) \to \operatorname{Complex}\left(\right),\; \left(\operatorname{Antitone}\left(k\right) \land \left(0 < h \land \left(\left(\forall c \in \operatorname{Real}\left(\right), d \in \operatorname{Real}\left(\right),\; \left(c \in C \land \left(d \in C \land c \ne d\right)\right) \Rightarrow h \le \operatorname{abs}\left(c - d\right)\right) \land \left(\operatorname{Measurable}\left(f\right) \land \left(\forall x \in \operatorname{Real}\left(\right),\; \left(\neg \left(\exists c \in \operatorname{Real}\left(\right),\; c \in C \land x \in \operatorname{Icc}\left(c - e, c + e\right)\right)\right) \Rightarrow f\left(x\right) = 0\right)\right)\right)\right)\right) \Rightarrow 4 \cdot \operatorname{ofReal}\left(1 - \frac{2 \cdot e}{h}\right) \cdot \operatorname{lintegral}\left(\operatorname{restrict}\left(\operatorname{volume}\left(\right), \operatorname{Ioi}\left(e\right)\right), (t: \operatorname{Real}\left(\right) \mapsto k\left(\operatorname{nnnorm}\left(t\right)\right))\right) \cdot \operatorname{mass}\left(f\right) \le \operatorname{energy}\left(k, f\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/TestFunctions/SeparatedCellEnergy.separated_cell_energy_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let C be a finite set of real centers whose distinct elements are separated by at least h, with h positive. A measurable complex source f vanishes outside the union of the closed intervals [c-e,c+e], with any real halfwidth e. For every antitone nonnegative extended radial kernel k, its full symmetric Dirichlet energy is at least four times the nonnegative part of 1-2e/h, the one-sided radial tail beyond e, and the extended squared mass of f. Negative halfwidth gives empty support and a zero source; for 2e>h the coefficient is zero. The coefficient is positive exactly when 2e<h.

In the geometric range 0≤2e≤h, fix a point in one occupied cell. On either exterior ray, assign every other occupied interval of length 2e to the final segment of a block of length h. Separation makes the full blocks disjoint. Antitonicity compares the kernel integral on each retained prefix with the integral on its final segment. Sum only these finitely many blocks, and retain the uncovered remainder of the ray. This yields the fraction 1-2e/h of each ray tail. The two source-cell offsets give a tail sum at least twice the tail beyond e. Endpoint changes are null; no infinite integral is subtracted. The finite-integral block comparison is a constant-weight case of Steffensen’s inequality, as stated in Pečarić, Perušić Pribanić and Smoljak Kalamir, Theorem 1.1, doi:10.1186/s13660-015-0702-8. Here the block argument is carried out directly in extended nonnegative arithmetic.

The same actual source f enters both the mass and the pair energy. Retaining the support times its complement and its complement times the support supplies a further factor two. No square-integrability or finite-energy assumption is required, and singular kernels may have infinite value at the origin. The estimate has no dependence on the number or total diameter of cells and assumes no Riemann hypothesis. It is a support-restricted energy estimate; complete Weil positivity also requires the native gamma normalization, prime and pole terms, and all-test positivity does not follow from this restricted family.

## References

- Truth anchor: `D5/S3/Weil/TestFunctions/SeparatedCellEnergy.separated_cell_energy_lower`
- Dependency: [D5/S3/Weil/TestFunctions/ExteriorDirichletEnergy](ExteriorDirichletEnergy.md)
