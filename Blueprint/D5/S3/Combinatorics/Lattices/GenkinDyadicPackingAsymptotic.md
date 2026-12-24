# Uniform upper bounds for Genkin’s dyadic packings

## Abstract

In large dimension every dyadic-difference packing has at most a vanishing relative gain over 2ⁿ⁻¹.

**Theorem 1.1 (Finiteness and a quantitative upper bound).**

Lean statement: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic.finite_and_ncard_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic.finite_and_ncard_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases*. DOI: [10.48550/arXiv.2612.19109](https://doi.org/10.48550/arXiv.2612.19109). URL: <https://arxiv.org/abs/2612.19109v1>.

*Commentary.*

In every positive dimension n, a feasible set consists of zero-sum integer vectors whose ordered differences lie in the union of the nonnegative dyadic dilates of the one-sided difference set. Every such set is finite and its cardinality is at most 2ⁿ⁻¹ + 225n⁸(9999/5000)ⁿ. The finite proof uses primary and secondary parity classes, bounds on repeated labels, exterior-point concentration and a two-center midpoint bound. An infinite set would contain a finite subset exceeding the uniform finite cap in its dimension.

**Theorem 1.2 (One threshold for every feasible set).**

Lean statement: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic.eventually_ncard_set_lt_mul`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic.eventually_ncard_set_lt_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases*. DOI: [10.48550/arXiv.2612.19109](https://doi.org/10.48550/arXiv.2612.19109). URL: <https://arxiv.org/abs/2612.19109v1>.

*Commentary.*

For each real ε > 0 one N ≥ 1 works for every n ≥ N and every feasible set P. Its cardinality is strictly below (1 + ε)2ⁿ⁻¹ because 450n⁸(9999/10000)ⁿ tends to zero.

**Theorem 1.3 (Refutation of the uniform gain in Section 9).**

Lean statement: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic.not_uniform_packing_gain`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic.not_uniform_packing_gain` (`✓ std3`). ∎

*Resolves.* `Problems/genkin-2026-uniform-dyadic-packing-gain` (refuted) by `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic.not_uniform_packing_gain`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"genkin-2026-uniform-dyadic-packing-gain","declaration_gid":"D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic.not_uniform_packing_gain","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Vadim Genkin (2026). *Unique multiset sums in finite abelian groups: odd order, gluing, and the small cases*. DOI: [10.48550/arXiv.2612.19109](https://doi.org/10.48550/arXiv.2612.19109). URL: <https://arxiv.org/abs/2612.19109v1>.

*Commentary.*

Section 9 asks whether there is a single ε > 0 such that in each positive dimension some feasible set has size at least (1 + ε)2ⁿ⁻¹. For any proposed ε, its threshold dimension already contradicts the weak lower inequality. Finiteness and the uniform cap make the largest attainable cardinality well defined in every positive dimension.

## References

- Truth anchor: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic.eventually_ncard_set_lt_mul`
- Truth anchor: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic.finite_and_ncard_le`
- Truth anchor: `D5/S3/Combinatorics/Lattices/GenkinDyadicPackingAsymptotic.not_uniform_packing_gain`
- Dependency: [D5/S3/Combinatorics/Lattices/GenkinDyadicPackingCounts](GenkinDyadicPackingCounts.md)
