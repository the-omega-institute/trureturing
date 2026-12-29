# The exact five-letter Ulam anticode classification

## Abstract

Admissible five-letter Ulam anticodes of diameter at most two have maximum size eighteen and exactly three orbits of maximizers.

Two permutations of five symbols are at Ulam distance at most two exactly when they share an ordered subsequence of length three. A family is admissible if this holds for each pair of distinct members, no ordered triple is common to the whole family, and every radius-one Ulam ball misses some member. Two families lie in the same orbit if a common symbol relabelling and optional simultaneous reversal of positions takes one family to the other.

**Theorem 1.1 (Attainment and unique orbit classification).**

$$(\forall F \in \operatorname {Family},\; (\operatorname {Admissible}\left(F\right)) \Rightarrow (\operatorname {Finset.card}\left(F\right) \le 18)) \land ((\forall i \in \operatorname {Fin}\left(3\right),\; (\operatorname {Admissible}\left(\operatorname {representative}\left(i\right)\right)) \land (\operatorname {Finset.card}\left(\operatorname {representative}\left(i\right)\right) = 18)) \land (\forall F \in \operatorname {Family},\; (\operatorname {Admissible}\left(F\right)) \Rightarrow ((\operatorname {Finset.card}\left(F\right) = 18) \Rightarrow (\exists i \in \operatorname {Fin}\left(3\right),\; (\operatorname {SameOrbit}\left(F, \operatorname {representative}\left(i\right)\right)) \land (\forall j \in \operatorname {Fin}\left(3\right),\; (\operatorname {SameOrbit}\left(F, \operatorname {representative}\left(j\right)\right)) \Rightarrow (j = i))))))$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveResult.result` (`✓ std3`). ∎

*Resolves.* `Problems/sun-zhao-ge-2026-ulam-anticode-five` (proved) by `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveResult.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"sun-zhao-ge-2026-ulam-anticode-five","declaration_gid":"D5/S0/Certificates/Combinatorics/UlamAnticodeFiveResult.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Commentary.*

The displayed statement expands `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Result`.

Relabel a member to the identity. Only cylinders defined by a triple in the identity can contain the resulting clique. By `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.check_sound`, the accepted search tree forces any anchored clique of size at least eighteen that escapes these cylinders to be a target of size eighteen.

Each representative is admissible and has eighteen members. Transporting the certificate targets through the permutation encoding and undoing the anchoring relabelling gives a representative orbit for each maximizer. Pairwise separation of the representatives makes its index unique.

## References

- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.Result`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.check_sound`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveResult.result`
- Dependency: [D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate](UlamAnticodeFiveCertificate.md)
- Dependency: [D5/S0/Certificates/Combinatorics/UlamAnticodeFiveOrbitAction](UlamAnticodeFiveOrbitAction.md)
- Dependency: [D5/S0/Certificates/Combinatorics/UlamAnticodeFiveRepresentative](UlamAnticodeFiveRepresentative.md)
- Dependency: [D5/S0/Certificates/Combinatorics/UlamAnticodeFiveWordBinding](UlamAnticodeFiveWordBinding.md)
