# Kriepke’s Open Problem 5.19

## Abstract

The conserved landscape 01*01 satisfies the one-step identity at q = 2.

**Definition 1.1 (The printed equivalence).**

$$claim \Leftrightarrow \left(\forall A \in \operatorname{List} \mathbb{Z},\; \forall a \in \mathbb{Z} \to \mathbb{F}_{2},\; \forall q \in \mathbb{Z},\; q \in A \Rightarrow \left(\operatorname{strict}\left(A, a, q\right) \Leftrightarrow \operatorname{identity}\left(A, a, q\right)\right)\right)$$

*Formalization.* `D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation.claim` (`✓ std3`).

*Citation.* Björn Kriepke (2026). *Shift-invariant functions with the polynomial composition property*. URL: <https://arxiv.org/pdf/2611.41513v1#page=47>.

*Commentary.*

Open Problem 5.19 of arXiv:2611.41513v1, PDF p. 47, asks whether quasi-conservation with special index q is equivalent to the one-step identity. A is a finite list of integer offsets and a assigns a Boolean bit to each offset. Repeated offsets give the same test. Every finite support has such a representation. Definition 3.11 takes q arbitrarily in A, so the claim includes both positive and negative offsets.

At site i, c(x) tests whether x(i + r) equals a(r) for every r in A. Strict quasi-conservation at q requires that c be nonconserved, that q belong to A, and that matches at i and i + r with r in A force r = q. Conservation forbids every such pair of matches.

The predicate identity means c ∘ (id + c) = c + c⁽q⁾ ⊙ Sᑫc. The equality holds at every site i of every x : ℤ → Bool. The update adds c(x) by XOR, the shortened indicator c⁽q⁾ deletes offset q, and Sᑫc reads c(x) at i + q. The product is pointwise Boolean AND.

**Theorem 1.2 (The conserved counterexample).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/kriepke-2026-one-step-quasi-conservation` (refuted) by `D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kriepke-2026-one-step-quasi-conservation","declaration_gid":"D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Björn Kriepke (2026). *Shift-invariant functions with the polynomial composition property*. URL: <https://arxiv.org/pdf/2611.41513v1#page=47>.

*Acknowledgement.* C. Lyu, D. Zheng, M. Yuan, L. Hu (2026). *Shift-Invariant Permutations with Polynomial Composition: Construction and Algebraic Structure*. DOI: [10.48550/arXiv.2609.31174](https://doi.org/10.48550/arXiv.2609.31174). URL: <https://arxiv.org/abs/2609.31174v2>.

*Commentary.*

The witness 01*01 has support {−2, −1, 1, 2} and takes q = 2. The support has four distinct offsets, contains offsets of both signs, and omits zero. The witness is normalized since q is positive and a(q) = 1. Each pair of matches separated by a support offset would prescribe opposite values at a shared site. Hence a match survives the update because none of its tested bits flips. If an output match had a flipped tested bit, the match that caused that flip would also survive, contradicting the same overlap condition. The shortened and shifted indicators require opposite bits at i + 1, so their product vanishes. The identity therefore holds, and conservation excludes strict quasi-conservation.

Kriepke’s Table 1 already classifies 01*01 as conserved. The inclusive criterion of Lyu, Zheng, Yuan and Hu allows conserved landscapes. Their proof of Theorem 3.2 uses the one-step equation for necessity. Restriction to periodic configurations and Theorem A.1 give the bi-infinite criterion for their stated class of landscapes.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation.claim`
- Truth anchor: `D5/S1/Dynamics/Symbolic/KriepkeOneStepRefutation.result`
