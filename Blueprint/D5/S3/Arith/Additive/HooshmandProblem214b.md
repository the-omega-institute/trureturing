# Hooshmand's Problem 2.14(b)

## Abstract

Finite and infinite maximal right subfactor runs for one subset

**Definition 1.1 (Greedy choices).**

$$\forall (G : \operatorname{Type} u) [\operatorname{Group}\left(G\right)], \forall (\iota : \operatorname{Type} v) [\operatorname{LT}\left(\iota\right)], \forall (A : \operatorname{Set}\left(G\right)), \forall (f : \iota \to G), \operatorname{Greedy}\left(A, f\right) \Leftrightarrow (\forall (i : \iota), \forall (j : \iota), (i < j) \Rightarrow \neg (f\left(j\right) \in (A^{-1} \cdot A) \cdot \{f\left(i\right)\}))$$

*Formalization.* `D5/S3/Arith/Additive/HooshmandProblem214b.Greedy` (`✓ std3`).

*Citation.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

The first choice is arbitrary. At each later index the choice lies outside the right translates of the left difference set by all earlier choices.

**Definition 1.2 (Cover by right translates).**

$$\forall (G : \operatorname{Type} u) [\operatorname{Group}\left(G\right)], \forall (\iota : \operatorname{Type} v), \forall (A : \operatorname{Set}\left(G\right)), \forall (f : \iota \to G), \operatorname{Covers}\left(A, f\right) \Leftrightarrow (\forall (x : G), \exists (i : \iota), x \in (A^{-1} \cdot A) \cdot \{f\left(i\right)\})$$

*Formalization.* `D5/S3/Arith/Additive/HooshmandProblem214b.Covers` (`✓ std3`).

*Citation.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

Each group element belongs to a right translate of the left difference set by one of the choices.

**Definition 1.3 (Finite run at its least stopping index).**

$$\forall (G : \operatorname{Type} u) [\operatorname{Group}\left(G\right)], \forall (A : \operatorname{Set}\left(G\right)), \forall (N : \mathbb{N}), \forall (f : \operatorname{Fin}\left(N + 1\right) \to G), \operatorname{FiniteRSFA}\left(A, N, f\right) \Leftrightarrow ((\operatorname{Greedy}\left(A, f\right)) \land ((\operatorname{Covers}\left(A, f\right)) \land (\forall (n : \operatorname{Fin}\left(N + 1\right)), (n.\operatorname{val} < N) \Rightarrow \exists (x : G), \forall (i : \operatorname{Fin}\left(N + 1\right)), (i \le n) \Rightarrow \neg (x \in (A^{-1} \cdot A) \cdot \{f\left(i\right)\}))))$$

*Formalization.* `D5/S3/Arith/Additive/HooshmandProblem214b.FiniteRSFA` (`✓ std3`).

*Citation.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

The indices range from zero through N. All choices together cover the group, and each prefix ending before N leaves an element uncovered.

**Definition 1.4 (Infinite maximal run).**

$$\forall (G : \operatorname{Type} u) [\operatorname{Group}\left(G\right)], \forall (A : \operatorname{Set}\left(G\right)), \forall (f : \mathbb{N} \to G), \operatorname{InfiniteMaximalRSFA}\left(A, f\right) \Leftrightarrow ((\operatorname{Injective}\left(f\right)) \land ((\operatorname{Greedy}\left(A, f\right)) \land ((\operatorname{Covers}\left(A, f\right)) \land (\forall (n : \mathbb{N}), \exists (x : G), \forall (i : \mathbb{N}), (i \le n) \Rightarrow \neg (x \in (A^{-1} \cdot A) \cdot \{f\left(i\right)\})))))$$

*Formalization.* `D5/S3/Arith/Additive/HooshmandProblem214b.InfiniteMaximalRSFA` (`✓ std3`).

*Citation.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

An injective sequence of legal choices leaves some element uncovered at each finite prefix. The full sequence covers the group.

**Theorem 1.5 (Translated square differences).**

$$\forall (d : \mathbb{Q}), \forall (e : \mathbb{Q}), (\exists (t : \mathbb{Q}), (t + d)^{2} - t^{2} = e) \Leftrightarrow (d \ne 0 \lor e = 0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/HooshmandProblem214b.exists_add_sq_sub_sq_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

For nonzero rational displacement d and target e, take t = (e − d²)/(2d). Substitution gives (t + d)² − t² = e. At zero displacement the difference is always zero.

**Theorem 1.6 (Two choices and an infinite maximal run).**

$$\exists (G : \operatorname{Type}), \exists (group : \operatorname{Group}\left(G\right)), (\operatorname{Infinite}\left(G\right)) \land ((\operatorname{Countable}\left(G\right)) \land (\exists (A : \operatorname{Set}\left(G\right)), (\operatorname{Nonempty}\left(A\right)) \land ((\exists (f : \operatorname{Fin}\left(2\right) \to G), \operatorname{FiniteRSFA}\left(G, group, A, 1, f\right)) \land (\exists (g : \mathbb{N} \to G), \operatorname{InfiniteMaximalRSFA}\left(G, group, A, g\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/HooshmandProblem214b.result` (`✓ std3`). ∎

*Resolves.* `Problems/hooshmand-2026-problem-2-14b` (proved) by `D5/S3/Arith/Additive/HooshmandProblem214b.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hooshmand-2026-problem-2-14b","declaration_gid":"D5/S3/Arith/Additive/HooshmandProblem214b.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

Problem 2.14(b) asks for a single subset that admits both finite and infinite right subfactor algorithm runs, with maximality in the stronger infinite case. Use the multiplicative form of the countably infinite additive group (ℤ/2ℤ) × ℚ × ℚ. The subset consists of the points (0, t, t²) and (1, t, t² + u(t)), where u(0) = 1 and u(t) = t for all other rational t. Membership in the multiplicative translate (A⁻¹A)g corresponds to additive difference membership for x − g. At zero middle displacement, even differences have last coordinate zero and odd differences realize every nonzero last coordinate. For a nonzero middle displacement d, the quadratic difference (t + d)² − t² ranges over all rationals. The origin and (1, 0, 0) therefore give two legal choices with first cover at index one. The infinite run enumerates (0, 0, r) through the rational enumeration. Distinct enumerated points have a nonzero even vertical difference, so each next point is legal and exhibits a failure of its preceding prefix to cover. For any point (e, t, r), use the difference of the sheet point above (e, t) and the origin. The remaining vertical coordinate determines a member of the enumerated fiber whose translate covers the point.

## References

- Truth anchor: `D5/S3/Arith/Additive/HooshmandProblem214b.Covers`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandProblem214b.FiniteRSFA`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandProblem214b.Greedy`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandProblem214b.InfiniteMaximalRSFA`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandProblem214b.exists_add_sq_sub_sq_eq_iff`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandProblem214b.result`
