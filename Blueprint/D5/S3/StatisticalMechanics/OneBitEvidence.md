# How a single binary distinction forces an entropy gain

## Abstract

Minority segments force a quantitative empirical entropy gap.

Let A be a finite alphabet with decidable equality and B an arbitrary type of segments. Fix positive integers q and J. A reader assigns q observations in A to each segment. Choose a distinguished symbol a in A and any sequence of J segments. Repeated segments are allowed. DecidableEq(A) and Fintype(A) mean that the corresponding instances are supplied.

Write tᵢ(c) for the number of occurrences of c in segment i divided by q. The pooled frequency of c is the average of tᵢ(c) over all J segments. For a frequency vector t, its entropy is −∑c t(c) log t(c), using natural logarithms and assigning zero contribution to a zero frequency.

Give segment i the label yᵢ = 1 when tᵢ(a) = 1 and yᵢ = 0 otherwise. Write K = ∑ᵢ yᵢ and k = min(K, J − K). Thus k/J is the fraction of segments in the smaller class, with either class eligible in a tie.

In the statement, Reader(B,q,A) means B → Fin q → A and Tape(J,B) means Fin J → B. H(read,J,input) denotes pooled entropy. S(read,J,input) denotes ∑ᵢ H(read,1,fun _ => input i). K(read,a,J,input) denotes the label sum above. The functions div, mul and sub denote real division, multiplication and subtraction, with natural numbers converted to reals.

**Theorem 1.1 (The entropy gain forced by the minority class).**

$$\forall A \in Type,\; \forall B \in Type,\; \forall q \in \mathbb{N},\; DecidableEq\left(A\right) \Rightarrow \left(Fintype\left(A\right) \Rightarrow \left(\forall read \in Reader\left(B, q, A\right),\; 0 < q \Rightarrow \left(\forall a \in A,\; \forall J \in \mathbb{N},\; 0 < J \Rightarrow \left(\forall input \in Tape\left(J, B\right),\; div\left(div\left(min\left(K\left(read, a, J, input\right), sub\left(J, K\left(read, a, J, input\right)\right)\right), J\right), mul\left(4, q\right)\right) \le mul\left(q, sub\left(H\left(read, J, input\right), div\left(S\left(read, J, input\right), J\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/StatisticalMechanics/OneBitEvidence.empirical_slack` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put xᵢ = tᵢ(a). Whenever xᵢ differs from one, at most q − 1 observations equal a. Consequently every pair with different labels satisfies |xᵢ − xⱼ| ≥ 1/q. For all pairs we obtain (yᵢ − yⱼ)² ≤ q²(xᵢ − xⱼ)².

There are 2K(J − K) ordered pairs with different labels. Expanding the squared differences gives ∑ᵢ∑ⱼ(xᵢ − xⱼ)² = 2J² Var(x), where variance uses denominator J. Hence q²J² Var(x) ≥ K(J − K) = k(J − k) ≥ kJ/2.

The function −u log u + u²/2 is continuous on [0,1] and has second derivative 1 − 1/u ≤ 0 in the interior. Jensen’s inequality therefore bounds each coordinate’s entropy gain below by half its variance. Summing and retaining the distinguished coordinate gives H − S/J ≥ Var(x)/2 ≥ k/(4Jq²). Multiplication by q yields the stated bound, including k = 0.

## References

- Truth anchor: `D5/S3/StatisticalMechanics/OneBitEvidence.empirical_slack`
- Dependency: [D5/S3/StatisticalMechanics/OneBitGain](OneBitGain.md)
