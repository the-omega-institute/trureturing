# Dyadic nonvanishing of the middle elementary symmetric sum

## Abstract

An even list of nodes congruent to one modulo four has a nonzero middle elementary symmetric sum in a characteristic-zero domain where two is a nonunit.

**Theorem 1.1 (Nonvanishing for indexed nodes).**

$$\forall d: \mathbb{N}, \forall u: Fin\left(2 \cdot d\right) \to R, \sum_{S\in powersetCard\left(univ\left(Fin\left(2 \cdot d\right)\right), d\right)} \prod_{i\in S} (1 + 4 \cdot u\left(i\right)) \ne 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Interpolation/DyadicCentralElementary.central_elementary_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let R be a characteristic-zero commutative integral domain in which 2 is a nonunit. For every natural d, take any family u indexed by the integers from 0 to 2d−1. The sum is over d-element subsets of these indices, so repeated node values retain their multiplicities. At d = 0 the empty product is 1.

Expand each product in powers of 4. A fixed set of h perturbed indices occurs in exactly choose(2d−h,d−h) products. Write b(n) for its binary digit sum and V for the exponent of 2 in choose(2d,d). Kummer’s formula gives V = b(d). The difference between V and the exponent of 2 in choose(2d−h,d−h) is b(2d−h) − b(d−h), at most b(h) because 2d−h = 2(d−h)+h. Consequently every term with h ≥ 1 is divisible by 2^(V+1).

The constant contribution is 2^V times an odd integer. If the entire sum vanished, cancellation in R would make that odd integer divisible by 2. Its difference from 1 is even, which would make 2 a unit. This proves the asserted nonvanishing.

## References

- Truth anchor: `D5/S3/Analytic/Interpolation/DyadicCentralElementary.central_elementary_ne_zero`
