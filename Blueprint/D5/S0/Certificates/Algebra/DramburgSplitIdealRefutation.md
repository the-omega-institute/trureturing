# Scalar codimension and split ideals

## Abstract

A dual-number product refutes the splitting assertion in Dramburg Question 6.1.

**Definition 1.1 (Dramburg Question 6.1).**

$$\forall (k: \operatorname{Type} 0) (A: \operatorname{Type} 0) [\operatorname{Field}\left(k\right)] [\operatorname{Ring}\left(A\right)] [\operatorname{Algebra}\left(k, A\right)] (g: \mathbb{Z} \to \operatorname{Submodule}\left(k, A\right)) [\operatorname{GradedAlgebra}\left(g\right)], (\forall i < 0, g\left(i\right) = \perp) \to \operatorname{IsSemisimpleRing}\left(g\left(0\right)\right) \to \operatorname{adjoin}\left(k, (g\left(0\right) \cup g\left(1\right))\right) = \operatorname{top} \to (\forall i, \operatorname{ModuleFinite}\left(k, g\left(i\right)\right)) \to \forall (J: \operatorname{Ideal}\left(A\right)) [\operatorname{IsTwoSided}\left(J\right)], \operatorname{rank}\left(k, (A/J)\right) = \operatorname{rank}\left(k, g\left(0\right)\right) \to \operatorname{Bijective}\left((\operatorname{mk}_{J} \circ \operatorname{val}_{g})\right)$$

*Formalization.* `D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.claim` (`✓ std3`).

*Citation.* Darius Dramburg (2026). *Isomorphisms of graded semiconnected algebras*. DOI: [10.48550/arXiv.2609.03288](https://doi.org/10.48550/arXiv.2609.03288). URL: <https://arxiv.org/pdf/2609.03288v1#page=9>.

*Commentary.*

Dramburg, arXiv:2609.03288v1, §6, Question 6.1, printed page 9.

“Let A• be standard graded, locally finite and semiconnected. Let J ⊴ be an ideal with dim(A/J) = dim(A₀). Is J necessarily split?”

The Library note records the omitted ambient algebra after ⊴ and the reading J ⊴ A from Definition 4.1. The formal claim takes k and A in Type 0. The graded submodules g form an internal integer grading of the k-algebra A. Vanishing negative grades and semisimplicity of g(0) give semiconnectedness. The adjoin condition gives standard generation and module finiteness gives local finiteness. The dimension is scalar rank over k. J ranges over two-sided ideals, and the map in the conclusion is the degree-zero inclusion followed by the canonical quotient map. Its bijectivity is the isomorphism condition in Definition 4.1.

**Theorem 1.2 (The splitting assertion is false).**

$$\neg (\forall (k: \operatorname{Type} 0) (A: \operatorname{Type} 0) [\operatorname{Field}\left(k\right)] [\operatorname{Ring}\left(A\right)] [\operatorname{Algebra}\left(k, A\right)] (g: \mathbb{Z} \to \operatorname{Submodule}\left(k, A\right)) [\operatorname{GradedAlgebra}\left(g\right)], (\forall i < 0, g\left(i\right) = \perp) \to \operatorname{IsSemisimpleRing}\left(g\left(0\right)\right) \to \operatorname{adjoin}\left(k, (g\left(0\right) \cup g\left(1\right))\right) = \operatorname{top} \to (\forall i, \operatorname{ModuleFinite}\left(k, g\left(i\right)\right)) \to \forall (J: \operatorname{Ideal}\left(A\right)) [\operatorname{IsTwoSided}\left(J\right)], \operatorname{rank}\left(k, (A/J)\right) = \operatorname{rank}\left(k, g\left(0\right)\right) \to \operatorname{Bijective}\left((\operatorname{mk}_{J} \circ \operatorname{val}_{g})\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/dramburg-2026-question-6-1-split-ideals` (refuted) by `D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"dramburg-2026-question-6-1-split-ideals","declaration_gid":"D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Darius Dramburg (2026). *Isomorphisms of graded semiconnected algebras*. DOI: [10.48550/arXiv.2609.03288](https://doi.org/10.48550/arXiv.2609.03288). URL: <https://arxiv.org/pdf/2609.03288v1#page=9>.

*Commentary.*

Over any field k, take the product of the dual numbers over k with k. In degree zero take the scalar copy of k in the dual numbers and the last factor k. In degree one take the epsilon line in the first factor. All other grades are zero. The constant and epsilon parts decompose every element uniquely, the epsilon line has square zero, and multiplication by degree zero preserves that line. The two pieces generate the algebra. Both pieces are finite-dimensional and the degree-zero algebra is a product of fields.

Take the kernel of the first projection as J. The actual ideal quotient is isomorphic to the dual numbers by the first isomorphism theorem. The quotient and degree-zero algebra each have dimension two over k. The element (0, 1) lies in degree zero, is a nonzero idempotent, and maps to zero in the quotient. Thus the canonical composite fails injectivity. Taking k to be the rationals gives the Type 0 counterexample to the published universal assertion.

## References

- Truth anchor: `D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.claim`
- Truth anchor: `D5/S0/Certificates/Algebra/DramburgSplitIdealRefutation.result`
