# Marashdeh’s type inequality for conductor at most three times the multiplicity

## Abstract

Marashdeh's type inequality for conductor at most three times the multiplicity.

Let S be a proper numerical semigroup, let m be its least positive member, let F be its greatest gap, and put c = F + 1. The theorem counts the pseudo-Frobenius numbers and minimal generators. Its sum counts the members of S in the strict-left interval (f,F] for each pseudo-Frobenius number f.

**Theorem 1.1 (Marashdeh’s type inequality for conductor at most three times the multiplicity).**

$$\forall (S:\operatorname{AddSubmonoid}\left(\mathbb{N}\right)) (P:\operatorname{Parameters}\left(S\right)) , P.conductor \le 3 P.m \Rightarrow \operatorname{card}\left(P.pf\right) \le \operatorname{card}\left(P.primitives\right) - 1 + \sum_{f \in P.pf} \operatorname{card}\left(\operatorname{filterIn}\left(S, \operatorname{Ioc}\left(f, P.F\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/Marashdeh/Result.conjecture49_of_conductor_le_three_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohammad F. Marashdeh (2026). *An upper bound for the type of a numerical semigroup, and a reduction of Wilf’s conjecture*. DOI: [10.48550/arXiv.2608.12531](https://doi.org/10.48550/arXiv.2608.12531). URL: <https://arxiv.org/abs/2608.12531v1>.

*Commentary.*

The positive-offset case assigns each mixed lift to a first-layer primitive, a pair with second coordinate 2m, a second-layer primitive, or a pair of second-layer offsets. For ordinary pairs the difference recovers the source offset. When the ordinary pair would reach L, an intermediate member gives a replacement pair and the first-layer membership test excludes collisions. The wide pair assignment and the separate width-zero route complete the low charge.

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/Marashdeh/Result.conjecture49_of_conductor_le_three_mul`
- Dependency: [D5/S3/Arith/NumericalSemigroups/Marashdeh/ConductorCases](ConductorCases.md)
- Dependency: [D5/S3/Arith/NumericalSemigroups/Marashdeh/HighCharge](HighCharge.md)
- Dependency: [D5/S3/Arith/NumericalSemigroups/Marashdeh/WideCharge](WideCharge.md)
