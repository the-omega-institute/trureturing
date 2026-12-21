# Exponential failure sums

## Abstract

A linear bound on level multiplicities gives a quantitative exponential tail, and one absolute threshold makes both coloring budgets less than one.

Let U be a finite subset of an arbitrary type, R map that type to the natural numbers, and a,L be real. The variables j,m,C are natural unless specified otherwise.

**Theorem 1.1 (Exponential estimate from level multiplicities).**

$$0<a\land a\le1\land(\forall t\in U,L\le R(t))\land(\forall j,|\operatorname{filter}(t\in U,R(t)=j)|\le25j)\implies\sum_{t\in U}\exp(-aR(t))\le\frac{400}{a^2}\exp(-aL/2)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowTail.level_exp_sum_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

Split each exponential into two equal factors. The lower bound on R supplies the factor depending on L. The remaining sum is bounded by the geometrically decaying series of levels weighted by 25j.

**Theorem 1.2 (An absolute error threshold).**

$$\exists C\in\mathbb{N},50\le C\land921600\exp(-C/48)<1\land(\forall m\in\mathbb{N},50C<m\implies16/m+921600m\exp(-\sqrt{m}/2400)<1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowTail.exists_error_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* János Barát, Simona Boyadzhiyska and Andrea Freschi (2026). *Rainbow connecting 2-colorings of super-Dirac graphs*. DOI: [10.48550/arXiv.2609.11437](https://doi.org/10.48550/arXiv.2609.11437). URL: <https://arxiv.org/abs/2609.11437v1>.

*Commentary.*

The fair-color budget decays exponentially with C. The biased-color budget tends to zero as m tends to infinity, using exponential decay against a polynomial in the square root of m. One natural threshold satisfies both estimates.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowTail.exists_error_threshold`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyColoring/CirculantRainbowTail.level_exp_sum_le`
