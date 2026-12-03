# The existence clause of Conjecture 4.3

## Abstract

A simple finite group and a nonsimple finite group meet the global breadth bound, each without a nontrivial partition.

**Theorem 1.1 (Simple and nonsimple groups without a nontrivial partition).**

$$(\exists G \in Type,\; \exists m \in \operatorname{Group}\left(G\right),\; \exists f \in \operatorname{Finite}\left(G\right),\; \operatorname{IsSimpleGroup}\left(G\right) \land \neg \operatorname{Nonempty}\left(\operatorname{NontrivialSubgroupPartition}\left(G\right)\right) \land \operatorname{card}\left(G\right) \le \operatorname{B}\left(G\right) \cdot (\operatorname{B}\left(G\right) + 1)) \land (\exists K \in Type,\; \exists m \in \operatorname{Group}\left(K\right),\; \exists f \in \operatorname{Finite}\left(K\right),\; \neg \operatorname{IsSimpleGroup}\left(K\right) \land \neg \operatorname{Nonempty}\left(\operatorname{NontrivialSubgroupPartition}\left(K\right)\right) \land \operatorname{card}\left(K\right) \le \operatorname{B}\left(K\right) \cdot (\operatorname{B}\left(K\right) + 1))$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/Partitions/MuhieOteraRussoExistence.exists_simple_and_nonsimple_nonpartitioned` (`✓ std3`). ∎

*Resolves.* `Problems/muhie-otera-russo-2025-conjecture-4-3-existence` (proved) by `D5/S3/FiniteGroups/Partitions/MuhieOteraRussoExistence.exists_simple_and_nonsimple_nonpartitioned`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"muhie-otera-russo-2025-conjecture-4-3-existence","declaration_gid":"D5/S3/FiniteGroups/Partitions/MuhieOteraRussoExistence.exists_simple_and_nonsimple_nonpartitioned","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Muhie, Seid Kassaw; Otera, Daniele Ettore; Russo, Francesco G. (2025). *On the global breadth of finite groups with nontrivial partitions*. DOI: [10.48550/arXiv.2506.19675](https://doi.org/10.48550/arXiv.2506.19675). URL: <https://arxiv.org/abs/2506.19675v1>.

*Commentary.*

The second sentence of Conjecture 4.3 asks for both kinds of group in the class defined by (1.7). Each existential binder supplies a carrier, its group structure and its finiteness proof.

The alternating group on seven points is simple and has order 2520. The 280 products of two disjoint 3-cycles give a global breadth of at least 93. Shared nonidentity powers force one member of a hypothetical partition to contain elements of orders 3, 4, 5 and 7. Its order is then divisible by 420, so its index is at most six. If it were proper, simplicity would make the coset action faithful, forcing 2520 to be at most six factorial.

The product of the quaternion group of order eight with the cyclic group of order two has order 16. The kernel of projection onto the quaternion factor is proper and nontrivial. Three generators share a nonidentity square, so partition uniqueness places all three in one member, forcing that member to be the whole group. There are four square roots and sixteen fourth roots of the identity. The fourth-root count attains global breadth four, and the breadth bound is 16 ≤ 20.

The first sentence of Conjecture 4.3, concerning all the families of Theorem 2.1, remains open here.

## References

- Truth anchor: `D5/S3/FiniteGroups/Partitions/MuhieOteraRussoExistence.exists_simple_and_nonsimple_nonpartitioned`
- Dependency: [D5/S3/FiniteGroups/Partitions/MuhieOteraRussoBreadth](MuhieOteraRussoBreadth.md)
