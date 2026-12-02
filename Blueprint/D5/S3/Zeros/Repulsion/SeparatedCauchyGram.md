# Separated Frequencies and Exponential Gram Energy

## Abstract

Pairwise separation controls exponential Gram energy uniformly in every finite dimension.

For n natural, real frequencies x indexed by Fin n, complex coefficients c, and real t, write S(x,c,t)=sum_j c_j exp(i*x_j*t), where i is the imaginary unit, and E(c)=sum_j |c_j|^2. Every sum ranges over Fin n, pi denotes the circle constant, and delta is a positive separation between every pair of distinct frequencies.

**Theorem 1.1 (One common coefficient family on every oriented interval).**

$$\forall n\in \mathbb{N}, \forall x\in (Fin(n)\to \mathbb{R}), \forall delta\in \mathbb{R}, \forall c\in (Fin(n)\to \mathbb{C}), \forall a\in \mathbb{R}, \forall b\in \mathbb{R}, (0< delta\land (\forall r\in Fin(n), \forall s\in Fin(n), r\neq s\Rightarrow delta\le \lvert x_{r}-x_{s}\rvert))\Rightarrow \lvert \int_{a}^{b} \Vert S(x, c, t)\Vert^{2} dt-(b-a)E(c)\rvert \le\frac{2\pi}{delta}E(c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Zeros/Repulsion/SeparatedCauchyGram.exponential_gram_distortion_of_separated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix one frequency and partition its neighbors into those on the left and those on the right. On either side, divide each positive distance by delta and assign its natural-number floor. Every assigned integer is positive. Two distances in the same half-open bin [k,k+1) differ by less than one, contradicting separation for distinct neighbors. Thus the bin map is injective on each side separately.

Replacing each scaled distance by its floor increases its reciprocal square. Injectivity bounds each finite side sum by the complete Basel series pi^2/6. Adding both sides gives sum_j (x_i-x_j)^(-2) at most pi^2/(3*delta^2), with the totalized diagonal reciprocal equal to zero. The inverse-square Cauchy-row theorem then applies with K=pi/delta and yields the displayed error constant 2*pi/delta.

The coefficients are the same throughout the integral and its diagonal energy. The estimate allows empty families, zero coefficient energy and either orientation of the endpoints. Applied to a selected finite family of distinct zero ordinates, it requires that family's actual positive separation. It proves no separation or simplicity assertion for zeta zeros. Polynomial envelopes and their derivative terms require additional estimates.

## References

- Truth anchor: `D5/S3/Zeros/Repulsion/SeparatedCauchyGram.exponential_gram_distortion_of_separated`
- Dependency: [D5/S3/Zeros/Repulsion/CauchyGramBound](CauchyGramBound.md)
