# McCulloch–Lee Question 6.1(5)

## Abstract

An infinite monolithic family with a majority of elements of order sixty.

**Theorem 1.1 (Both order proportions for a monolithic family).**

Lean statement: `D5/S3/FiniteGroups/WreathProducts/McCullochLee.question_6_1_5`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/WreathProducts/McCullochLee.question_6_1_5` (`✓ std3`). ∎

*Resolves.* `Problems/mcculloch-lee-2026-monolithic-order-proportions` (proved) by `D5/S3/FiniteGroups/WreathProducts/McCullochLee.question_6_1_5`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mcculloch-lee-2026-monolithic-order-proportions","declaration_gid":"D5/S3/FiniteGroups/WreathProducts/McCullochLee.question_6_1_5","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ryan McCulloch and Lee Tae Young (2026). *Finite groups with many elements of the same order*. DOI: [10.48550/arXiv.2602.19340](https://doi.org/10.48550/arXiv.2602.19340). URL: <https://arxiv.org/html/2602.19340v2#S6.Thmthm1>.

*Commentary.*

Let Eₙ be the elementary abelian two-group of rank n and Gₙ the regular wreath product of A₅ by Eₙ. The ranks n ≥ 4 form an infinite set. The group cardinalities increase strictly with rank, so different ranks give nonisomorphic groups. For n ≥ 4 the group is finite and nonsolvable. The kernel of projection to Eₙ is its least nontrivial normal subgroup, and the quotient by that kernel is isomorphic to Eₙ.

Both questions use k = 60 and r = 1/2. Every element order divides k, so the dividing-order proportion is one. The exact-order proportion is strictly greater than r.

A normal subgroup meeting the base nontrivially contains a full coordinate factor by taking commutators and using simplicity of A₅. Translations then give all coordinate factors. The base has trivial centralizer, so every nontrivial normal subgroup meets it.

A nonidentity translation has q = 2ⁿ⁻¹ two-point orbits. Squaring an element over that translation produces one product and its reversed product on each pair. The products range uniformly over q independent copies of A₅. Orders two, three and five occur in A₅ with frequencies 15/60, 20/60 and 24/60. The union bound gives more than 5/8 of tuples containing all three orders when q ≥ 8. Those tuples give elements of order sixty, and the nonidentity translation cosets occupy at least 15/16 of Gₙ.

## References

- Truth anchor: `D5/S3/FiniteGroups/WreathProducts/McCullochLee.question_6_1_5`
