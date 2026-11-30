# Hooshmand's Problem 2.14(c)

## Abstract

The positive finite stopping indices all occur on one subset, with either choice of infinite behavior.

**Theorem 1.1 (Prescribed differences with a spare integer coordinate).**

$$\forall (H: \operatorname{Type} u) [\operatorname{AddCommGroup}\left(H\right)] [\operatorname{Countable}\left(H\right)], \forall (D: \operatorname{Set}\left((H \times \mathbb{Z})\right)), (0 \in D) \Rightarrow ((\forall (d: H \times \mathbb{Z}), (d \in D) \Rightarrow (-d \in D)) \Rightarrow ((\forall (d: H \times \mathbb{Z}), (d.2 \ne 0) \Rightarrow (d \in D)) \Rightarrow (\exists (A: \operatorname{Set}\left((H \times \mathbb{Z})\right)), (\operatorname{Nonempty}\left(A\right)) \land (A - A = D))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/HooshmandProblem214c.exists_nonempty_sub_self_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

Enumerate the prescribed set D. For a displacement of height t, place two points with that difference in an interval of integer heights of width |t|. Start the next interval one unit beyond the last endpoint. Differences within a block are zero or the enumerated displacement with either sign. Between blocks all differences have nonzero height and therefore already belong to D. Each displacement in D occurs within its own block. Hooshmand's Proposition 2.3 also places pairs, using a strict cardinal inequality for the forbidden set. Here the integer coordinate gives the separation even when the forbidden set is countably infinite.

**Theorem 1.2 (Both exact RSFA number spectra).**

$$\forall (b: \operatorname{Bool}), \exists (G: \operatorname{Type}), \exists (group: \operatorname{CommGroup}\left(G\right)), \exists (count: \operatorname{Countable}\left(G\right)), \exists (infinite: \operatorname{Infinite}\left(G\right)), \exists (A: \operatorname{Set}\left(G\right)), (\operatorname{Nonempty}\left(A\right)) \land ((\forall (N: \mathbb{N}), (\exists (f: \operatorname{Fin}\left(N + 1\right) \to G), \operatorname{FiniteRSFA}\left(G, group, A, N, f\right)) \Leftrightarrow (1 \le N)) \land (((\exists (f: \mathbb{N} \to G), (\operatorname{Greedy}\left(A, f\right)) \land (\forall (n: \mathbb{N}), \exists (x: G), \forall (i: \mathbb{N}), (i \le n) \Rightarrow (\neg (x \in (A^{-1} \cdot A) \cdot \{f\left(i\right)\})))) \Leftrightarrow (b = \operatorname{true})) \land ((b = \operatorname{true}) \Rightarrow (\exists (f: \mathbb{N} \to G), \operatorname{InfiniteMaximalRSFA}\left(G, group, A, f\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/HooshmandProblem214c.result` (`✓ std3`). ∎

*Resolves.* `Problems/hooshmand-2026-problem-2-14c` (proved) by `D5/S3/Arith/Additive/HooshmandProblem214c.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hooshmand-2026-problem-2-14c","declaration_gid":"D5/S3/Arith/Additive/HooshmandProblem214c.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

Use the same countably infinite abelian carrier in both branches. In additive coordinates it is the direct sum of one cyclic factor of each order at least two, followed by two integer coordinates. The forbidden differences are the nonzero points on the cyclic axes, together with the nonzero points on the first integer axis when b is true. All forbidden differences have last coordinate zero. The prescribed-difference theorem realizes their complement as A − A. On the multiplicative form of the group, membership in the right translate by g is exactly the condition that x − g lies in A − A.

A bijective enumeration of an allowed axis is greedy. A point outside the forbidden set is covered by the choice zero. A forbidden point on the chosen axis is covered by itself. For a point on a different axis, subtract a nonzero choice on the chosen axis to obtain a difference with two nonzero projections. Every full allowed axis therefore covers the group. A later point witnesses the gap after any proper prefix. The axis of order N + 1 attains every positive N. A nonzero point of the order-two axis added to a sole choice is uncovered, which excludes index zero.

In the false branch, differences from the first choice lie on individual finite axes. The axis of the second choice is forced for all later differences because distinct axes give a mixed difference. The choices are distinct, so they cannot yield a sequence indexed by all natural numbers in that finite axis. In the true branch, enumerate the first integer axis bijectively. The enumeration is greedy, every finite prefix has a gap, and the full range covers. The same subset in each branch supplies every finite index and the stated infinite behavior.

The RSFA predicates from Problem 2.14(b) use the least covering index N, so a finite run makes N + 1 choices. Greedy means that each choice avoids all earlier right translates. The maximal infinite predicate also requires injectivity, a gap after each finite prefix, and a cover by the entire range. Lemma 2.9 and Theorem 2.12(a–b) relate these run conditions to directness and right subfactors.

## References

- Truth anchor: `D5/S3/Arith/Additive/HooshmandProblem214c.exists_nonempty_sub_self_eq`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandProblem214c.result`
- Dependency: [D5/S3/Arith/Additive/HooshmandProblem214b](HooshmandProblem214b.md)
