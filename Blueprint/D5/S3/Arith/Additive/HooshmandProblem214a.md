# Hooshmand's Problem 2.14(a)

## Abstract

For every subset of an infinite group there is a first-covering finite run or a noncovering infinite run.

**Theorem 1.1 (A finite stopping run or a nonmaximal infinite run).**

$$\forall (G: \operatorname{Type} u) [\operatorname{Group}\left(G\right)] [\operatorname{Infinite}\left(G\right)], \forall (A: \operatorname{Set}\left(G\right)), (\exists (N: \mathbb{N}), \exists (f: \operatorname{Fin}\left(N + 1\right) \to G), \operatorname{FiniteRSFA}\left(A, N, f\right)) \lor (\exists (f: \mathbb{N} \to G), (\operatorname{Injective}\left(f\right)) \land ((\operatorname{Greedy}\left(A, f\right)) \land ((\neg (\operatorname{Covers}\left(A, f\right))) \land (\forall (n: \mathbb{N}), \exists (x: G), \forall (i: \mathbb{N}), i \le n \Rightarrow \neg (x \in (A^{-1} \cdot A) \cdot \{f\left(i\right)\})))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/HooshmandProblem214a.result` (`✓ std3`). ∎

*Resolves.* `Problems/hooshmand-2026-problem-2-14a` (refuted) by `D5/S3/Arith/Additive/HooshmandProblem214a.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hooshmand-2026-problem-2-14a","declaration_gid":"D5/S3/Arith/Additive/HooshmandProblem214a.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

The theorem uses Greedy, Covers, and FiniteRSFA from the formalization of Problem 2.14(b). Section 2.2 permits any first choice and requires each later choice to avoid the earlier right translates of the left difference set. The finite branch stops at the first covering index N and has N + 1 choices, including one choice when N = 0. The infinite branch supplies an injective sequence, a gap at every finite prefix, and failure of full coverage. Maximality of a run means full coverage in §2.2, as illustrated by the two runs in Example 2.11.

If any legal finite history covers, each earlier prefix misses its next choice, so this history gives a first covering run. In the absence of a finite covering run, append a missed point to each legal prefix and take the last entries of the coherent histories. For a nonempty subset the identity belongs to the difference set, which makes the resulting sequence injective. Drop its first term. If a remaining translate contained the omitted term, inversion in the difference set would put the corresponding later choice in the original first translate. This contradicts its legality. For the empty subset all translates are empty, and an embedding of the naturals supplies the run.

Either branch excludes the universal premise of Problem 2.14(a). Theorem 2.12(f) requires all runs to be infinite and at least one to be maximal. Example 2.11 exhibits that weaker situation on the integers. The premise of Question 2.15 is the excluded universal premise.

## References

- Truth anchor: `D5/S3/Arith/Additive/HooshmandProblem214a.result`
- Dependency: [D5/S3/Arith/Additive/HooshmandProblem214b](HooshmandProblem214b.md)
