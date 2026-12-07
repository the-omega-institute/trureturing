# A prime ideal outside every finite principal-intersection representation

## Abstract

One prime ideal on the real line refutes the representation in Estaji Problem 6.1 at every positive order.

**Definition 1.1 (Zero set of a continuous real function).**

$$\operatorname{Z}\left(f\right) = \{x \in X \mid f(x) = 0\}$$

*Formalization.* `D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.zeroSet` (`✓ std3`).

*Citation.* Ali Akbar Estaji (2026). *n-absorbing ideals of rings of continuous functions I: minimal primes, common zero sets, and non-z ideals*. URL: <https://arxiv.org/html/2611.26977v1#S6>.

*Commentary.*

The function belongs to C(X), the ring of continuous real-valued functions on a topological space X. Its zero set consists of the points mapped to zero.

**Definition 1.2 (Closure under enlarging zero sets).**

$$\operatorname{IsZIdeal}\left(Q\right) \Leftrightarrow (\forall g \in \operatorname{C}\left(X\right),\; \forall f \in \operatorname{C}\left(X\right),\; g \in Q \Rightarrow \left(\operatorname{Z}\left(g\right) \subseteq \operatorname{Z}\left(f\right) \Rightarrow f \in Q\right))$$

*Formalization.* `D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.IsZIdeal` (`✓ std3`).

*Citation.* Ali Akbar Estaji (2026). *n-absorbing ideals of rings of continuous functions I: minimal primes, common zero sets, and non-z ideals*. URL: <https://arxiv.org/html/2611.26977v1#S6>.

*Commentary.*

For any ideal Q of C(X), membership of g extends to any f whose zero set contains the zero set of g. This predicate alone permits the whole ring.

**Definition 1.3 (Absorption of a product after deleting one factor).**

$$\operatorname{Abs}\left(I, n\right) \Leftrightarrow (\operatorname{Proper}\left(I\right) \land (\forall a \in \operatorname{Fin}\left(n + 1\right) \to R,\; \operatorname{prod}\left(a\right) \in I \Rightarrow \left(\exists j \in \operatorname{Fin}\left(n + 1\right),\; \operatorname{omit}\left(a, j\right) \in I\right)))$$

*Formalization.* `D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.IsNAbsorbing` (`✓ std3`).

*Citation.* Ali Akbar Estaji (2026). *n-absorbing ideals of rings of continuous functions I: minimal primes, common zero sets, and non-z ideals*. URL: <https://arxiv.org/html/2611.26977v1#S6>.

*Commentary.*

I is an ideal of a commutative ring R. Proper means I differs from the top ideal. Fin(m) indexes m positions. omit(a,j) is the product of the n entries of a other than entry j. The expression prod(a) multiplies all n+1 entries.

**Definition 1.4 (Existence of a positive order satisfying Problem 6.1).**

$$claim = (\exists n \in \mathbb{N},\; 0 < n \land \left(\forall X \in Ty,\; \forall I \in \operatorname{J}\left(X\right),\; \operatorname{Abs}\left(I, n\right) \Rightarrow \left(\left(\neg \operatorname{IsZIdeal}\left(I\right)\right) \Rightarrow \left(\exists k \in \mathbb{N},\; \exists Q \in \operatorname{J}\left(X\right),\; \operatorname{Abs}\left(Q, n\right) \land \left(\operatorname{IsZIdeal}\left(Q\right) \land (\exists f \in \operatorname{Fin}\left(k\right) \to \operatorname{C}\left(X\right),\; I = \operatorname{Inf}\left(Q, \operatorname{Inf}\left(\operatorname{Fin}\left(k\right), \lambda i. \operatorname{Span}\left(\{f(i)\}\right)\right)\right))\right)\right)\right)\right))$$

*Formalization.* `D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.claim` (`✓ std3`).

*Citation.* Ali Akbar Estaji (2026). *n-absorbing ideals of rings of continuous functions I: minimal primes, common zero sets, and non-z ideals*. URL: <https://arxiv.org/html/2611.26977v1#S6>.

*Commentary.*

Ty denotes Tychonoff spaces, taken to be Hausdorff and completely regular. The claim asks whether there exists a positive order n for which the source representation holds for every such X and ideal I. Each Abs predicate uses that same order n. J(X) denotes the ideals of C(X). Span denotes a principal ideal when applied to a singleton. The inner Inf binds i over Fin(k) and is the whole ring for k=0. This is the forward direction from a non-z, n-absorbing I.

**Theorem 1.5 (The representation fails).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/estaji-problem-6-1` (refuted) by `D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"estaji-problem-6-1","declaration_gid":"D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Ali Akbar Estaji (2026). *n-absorbing ideals of rings of continuous functions I: minimal primes, common zero sets, and non-z ideals*. URL: <https://arxiv.org/html/2611.26977v1#S6>.

*Commentary.*

On the usual real line let u(x)=|x| and let b(x)=exp(-1/|x|) off zero, with b(0)=0. Both vanish just at zero. A multiplier expressing a power u^m as a multiple of b would equal x^m exp(1/x) for x>0, contradicting continuity at zero. A prime ideal P containing b and avoiding the powers of u exists by prime ideal separation. Its omission of u makes it non-z. For every positive n, primeness supplies a factor in P and a different factor can be omitted. If f generated P, then f would vanish just at zero. Primeness puts sqrt(|f|) in P because its fourth power is f squared. Writing sqrt(|f|)=mf would force m squared times |f| to be one off zero, contradicting continuity at zero. Thus if P lay in each proposed principal ideal, none of its generators could belong to P. Any z-ideal Q containing P contains u. Consequently u times the product of the generators is in the proposed intersection and outside P. The empty product is one. This same P excludes representations for all positive n, even without an absorption condition on Q.

## References

- Truth anchor: `D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.IsNAbsorbing`
- Truth anchor: `D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.IsZIdeal`
- Truth anchor: `D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.claim`
- Truth anchor: `D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.result`
- Truth anchor: `D5/S3/Arith/PrimeIdeals/EstajiProblem61Refutation.zeroSet`
