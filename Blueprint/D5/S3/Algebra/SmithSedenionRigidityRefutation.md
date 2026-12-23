# Failure of sedenion Catalan rigidity

## Abstract

Norm equality at two leaves can hold in the real sedenions with a nonassociative generated subalgebra.

**Definition 1.1 (The sedenion rigidity equivalence).**

$$\operatorname{claim} = \forall N \in \mathbb{N}, 1 \le N \implies \forall x: \operatorname{Fin}\left(N\right) \to S, (\forall i \in \operatorname{Fin}\left(N\right), x\left(i\right) \neq 0) \implies (\operatorname{Norm}\left(\operatorname{A}\left(N, x\right)\right) = \prod_{i \in \operatorname{Fin}\left(N\right)} \operatorname{Norm}\left(x\left(i\right)\right) \iff \operatorname{AssocGenerated}\left(x\right))$$

*Formalization.* `D5/S3/Algebra/SmithSedenionRigidityRefutation.claim` (`✓ std3`).

*Citation.* Terence R. Smith (2026). *Catalan-Averaged Products in the Octonions: Quaternionic Rigidity, Exact Bilinear Recurrence, and Non-Associative Exponential Decay*. DOI: [10.48550/arXiv.2611.38059](https://doi.org/10.48550/arXiv.2611.38059). URL: <https://arxiv.org/abs/2611.38059v1>.

*Commentary.*

Terence R. Smith, arXiv:2611.38059v1 (26 November 2026), Open Problem 7.3, asks whether the Universal Rigidity Theorem (Theorem 4.2) fails in the sixteen-dimensional sedenions. Its proposed extension quantifies over every positive leaf count N and every ordered tuple of nonzero real sedenions.

Write S for the real sedenion space of two octonion blocks. A is the uniform Catalan average of the ordered product, over all full binary trees with N leaves, divided by the Catalan number C at N−1. Norm is the ordinary Euclidean norm of all sixteen coordinates. AssocGenerated means that the intersection of all unital real subalgebras containing the tuple is associative.

Write f₀,…,f₇ for Smith's octonion basis e₀,…,e₇. Its positive cyclic triples are (1,2,4), (2,3,5), (3,4,6), (4,5,7), (5,6,1), (6,7,2), and (7,1,3), as in equations (3)–(4). The coordinate map sends these eight basis vectors to the D5 basis vectors indexed 0,1,2,4,3,6,7,5, with a minus sign at index 7 for f₆. Transport of D5.S3.VertexAlgebra.MonsterTwistedOctonionNorm.mul agrees with the bilinear extension of Smith's table on all real vectors. The Cayley–Dickson multiplication on pairs is (a,b)(c,d) = (ac − conj(d)b, da + b conj(c)), extending equation (6).

**Theorem 1.2 (Norm equality does not imply associativity).**

$$\neg (\forall N \in \mathbb{N}, 1 \le N \implies \forall x: \operatorname{Fin}\left(N\right) \to S, (\forall i \in \operatorname{Fin}\left(N\right), x\left(i\right) \neq 0) \implies (\operatorname{Norm}\left(\operatorname{A}\left(N, x\right)\right) = \prod_{i \in \operatorname{Fin}\left(N\right)} \operatorname{Norm}\left(x\left(i\right)\right) \iff \operatorname{AssocGenerated}\left(x\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/SmithSedenionRigidityRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/smith-2026-sedenion-catalan-rigidity` (refuted) by `D5/S3/Algebra/SmithSedenionRigidityRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"smith-2026-sedenion-catalan-rigidity","declaration_gid":"D5/S3/Algebra/SmithSedenionRigidityRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Terence R. Smith (2026). *Catalan-Averaged Products in the Octonions: Quaternionic Rigidity, Exact Bilinear Recurrence, and Non-Associative Exponential Decay*. DOI: [10.48550/arXiv.2611.38059](https://doi.org/10.48550/arXiv.2611.38059). URL: <https://arxiv.org/abs/2611.38059v1>.

*Commentary.*

Take X = (f₁, −f₂) and B = (f₃, 0). They are nonzero, and XB = (f₇, f₅). At two leaves there is precisely one ordered full binary tree, so A₂(X,B) = XB. The squared Euclidean norms of X, B, and XB are 2, 1, and 2, respectively. Thus the norm of the average equals the product of the norms.

The generated real unital subalgebra contains X and B. The same product gives XX = (−2f₀, 0), (XX)B = (−2f₃, 0), and X(XB) = (−2f₃, −2f₆). The second blocks differ, contradicting associativity. This refutes the implication from equality to associativity and hence the proposed equivalence. Open Problem 7.3 also asks about growth and collapse rates and other tree measures, which remain separate questions.

## References

- Truth anchor: `D5/S3/Algebra/SmithSedenionRigidityRefutation.claim`
- Truth anchor: `D5/S3/Algebra/SmithSedenionRigidityRefutation.result`
- Dependency: [D5/S3/VertexAlgebra/MonsterTwistedOctonionNorm](../VertexAlgebra/MonsterTwistedOctonionNorm.md)
