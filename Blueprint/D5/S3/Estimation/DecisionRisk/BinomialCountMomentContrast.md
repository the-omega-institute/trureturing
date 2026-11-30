# The first unmatched moment in binomial counts

## Abstract

Repeated binary readings at a shared intensity reveal the first unmatched moment.

**Theorem 1.1 (Signed cells and total variation).**

$$(0\le j\le n<d\Rightarrow \operatorname{C}\left(n, j\right)=0),\quad (0\le j\le d\Rightarrow\operatorname{C}\left(d, j\right)=\operatorname{binom}\left(d, j\right)(-1)^{d - j}\Delta),\quad\frac{1}{2}\sum_{j=0}^{d}|\operatorname{C}\left(d, j\right)|=\frac{2^{d}}{2}|\Delta|$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/BinomialCountMomentContrast.count_contrast_at_first_unmatched_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let m and d be nonnegative integers. At each of m sites take a real weight wᵢ and a real intensity yᵢ. Write M(j,k) for the sum of wᵢ yᵢʲ (1−yᵢ)ᵏ. Suppose M(l,0)=0 for every l<d, and put Δ=M(d,0). The signed count cell C(n,j) equals binom(n,j) M(j,n−j) for 0≤j≤n.

Every cell vanishes for n<d. At n=d the signed cell j equals binom(d,j) (−1)^(d−j) Δ. Half the sum of the absolute cell values is 2^d |Δ| / 2. The identities allow signed weights, arbitrary real intensities, d=0, and Δ=0.

The recurrence M(j,k+1)=M(j,k)−M(j+1,k) propagates the vanishing moments to every lower total degree. On degree d it propagates the alternating sign. The absolute cell values then sum by the binomial theorem.

For two finite mixing probability laws on [0,1], take their weight difference on the union of their supports. Draw the intensity once and conditionally sample n independent Bernoulli trials. C(n,j) is the difference in probabilities of observing j successes. At d trials its half absolute sum is total variation. The sign of Δ fixes which count parity favors each law. For example, equal mass at 0 and 1 versus unit mass at 1/2 has Δ=1/4 at d=2. The signed count cells are 1/4, −1/2 and 1/4, giving total variation 1/2.

## References

- Truth anchor: `D5/S3/Estimation/DecisionRisk/BinomialCountMomentContrast.count_contrast_at_first_unmatched_moment`
