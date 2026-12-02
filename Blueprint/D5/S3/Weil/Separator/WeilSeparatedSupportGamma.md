# Separated support and the native gamma form

## Abstract

The native gamma form has a quantitative floor on finitely many separated support cells.

**Theorem 1.1 (A width and separation bound).**

$$\forall f \in \operatorname{WeilTestFunction}\left(\right), C \in \operatorname{Finset}\left(\operatorname{Real}\left(\right)\right), h \in \operatorname{Real}\left(\right), e \in \operatorname{Real}\left(\right),\; \left(0 < h \land \left(0 \le e \land \left(2 \cdot e \le h \land \left(\left(\forall c \in \operatorname{Real}\left(\right), d \in \operatorname{Real}\left(\right),\; \left(c \in C \land \left(d \in C \land c \ne d\right)\right) \Rightarrow h \le \operatorname{abs}\left(c - d\right)\right) \land \left(\forall x \in \operatorname{Real}\left(\right),\; \left(\neg \left(\exists c \in \operatorname{Real}\left(\right),\; c \in C \land x \in \operatorname{Icc}\left(c - e, c + e\right)\right)\right) \Rightarrow f\left(x\right) = 0\right)\right)\right)\right)\right) \Rightarrow \left(\left(1 - \frac{2 \cdot e}{h}\right) \cdot \left(\frac{192}{25} - 64 \cdot e\right) - \frac{549}{100}\right) \cdot \operatorname{l2Mass}\left(f\right) \le \operatorname{archimedeanConstant}\left(\right) \cdot \operatorname{l2Mass}\left(f\right) + \operatorname{archimedeanJumpEnergy}\left(f\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Separator/WeilSeparatedSupportGamma.separated_support_gamma_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let C be a finite set of real centers separated by at least h>0, and let 0≤2e≤h. The even smooth compactly supported complex test f vanishes outside the union of [c-e,c+e]. Write M for its squared L2 mass and E for its native positive-shift archimedean jump energy. The native gamma form is cM+E, where c is the native archimedean constant. Its lower bound depends on h and e, with no restriction on the number or total diameter of cells.

Use the first thirty-two positive exponential layers of the native gamma kernel, with rates a(j)=2j+1/2 for 0≤j<32. Their one-sided tail beyond e is T(e)=sum exp(-a(j)e)/a(j). Each layer is integrable, and the finite geometric sum is dominated by the native density at every positive distance. The inequality exp(-t)≥1-t gives 2T(e)≥H-64e, where H=sum 4/(4j+1)≥192/25. The native radial kernel is assigned infinity at zero, so the tail comparison includes e=0 without asserting a false pointwise comparison with the totalized real density at zero.

The separated-cell energy bound gives four times (1-2e/h)T(e)M in the full ordered-pair energy. That energy is exactly 2E; both exterior cross sectors are retained. Convert the nonnegative extended comparison to real arithmetic before using H-64e, which can be negative. Finally c≥-549/100 gives the displayed lower bound. This also covers empty support and the boundary 2e=h.

For h=2/3 and e=1/130 the coefficient is 129439/84500, which is 3/2+2689/84500. Supports with smaller halfwidth lie in these same wider cells and obey this bound as well. The five dyadic centers from -2 log 2 to 2 log 2 have the required separation because log 2>2/3. For even tests in this five-cell family, a prime ceiling and the nonnegative pole term would combine with the gamma margin to give Weil coercivity. For general finite cell families, full positivity also requires control of the combined pole and prime terms. This unconditional gamma estimate does not establish positivity on all Weil tests.

## References

- Truth anchor: `D5/S3/Weil/Separator/WeilSeparatedSupportGamma.separated_support_gamma_lower`
- Dependency: [D5/S3/Weil/Separator/WeilExteriorSupportEnergy](WeilExteriorSupportEnergy.md)
- Dependency: [D5/S3/Weil/TestFunctions/SeparatedCellEnergy](../TestFunctions/SeparatedCellEnergy.md)
