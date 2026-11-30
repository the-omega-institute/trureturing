# Transitivity of a singleton g-plus relation

## Abstract

The necessity implication of Rakić's singleton g-plus transitivity criterion fails over unital associative rings.

**Definition 1.1 (Necessity implication over rings).**

$$\forall (R: \operatorname{Type}) [\operatorname{Ring}\left(R\right)] (g: R \to \operatorname{Option}\left(R\right)), \operatorname{ReflexiveSelection}\left(g\right) \to (\forall (x y z: R), \operatorname{Plus}\left(g, x, y\right) \to \operatorname{Plus}\left(g, y, z\right) \to \operatorname{Plus}\left(g, x, z\right)) \to \forall (a b: R), \operatorname{Supported}\left(g, a\right) \to \operatorname{Supported}\left(g, b\right) \to \operatorname{Plus}\left(g, a, b\right) \to (\exists (z: R), z \neq b \land \operatorname{Plus}\left(g, b, z\right)) \to \operatorname{StrongPlus}\left(g, a, b\right)$$

*Formalization.* `D5/S3/ArithUnits/RakicTheorem319RingExtension.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dragan S. Rakić (2026). *A square analogue of the diamond order and a unified approach to the plus order*. DOI: [10.48550/arXiv.2611.34245](https://doi.org/10.48550/arXiv.2611.34245). URL: <https://arxiv.org/pdf/2611.34245v1#page=11>.

*Commentary.*

The space preorder on a unital associative ring compares x to y when x belongs to both yR and Ry. A reflexive selection g has at most one value at each x. Supported elements have a value u with xux = x and uxu = u. An empty value is allowed at any element.

Plus(g,x,y) requires the space comparison and a selected u at x with uyu = u. For a reflexive inverse u this is equivalent to x = xuyux, the equation in Definition 3.7. StrongPlus(g,x,y) requires the space comparison and selected values u and v at x and y with u below v in the minus order. This means that some h satisfies uhu = u, hu = hv and uh = vh.

Transitivity quantifies over all triples of ring elements. The distinct successor z ranges over the whole ring. The conclusion in (3.4) concerns supported a and b.

**Theorem 1.2 (Upper triangular counterexample).**

$$\neg (\forall (R: \operatorname{Type}) [\operatorname{Ring}\left(R\right)] (g: R \to \operatorname{Option}\left(R\right)), \operatorname{ReflexiveSelection}\left(g\right) \to (\forall (x y z: R), \operatorname{Plus}\left(g, x, y\right) \to \operatorname{Plus}\left(g, y, z\right) \to \operatorname{Plus}\left(g, x, z\right)) \to \forall (a b: R), \operatorname{Supported}\left(g, a\right) \to \operatorname{Supported}\left(g, b\right) \to \operatorname{Plus}\left(g, a, b\right) \to (\exists (z: R), z \neq b \land \operatorname{Plus}\left(g, b, z\right)) \to \operatorname{StrongPlus}\left(g, a, b\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/ArithUnits/RakicTheorem319RingExtension.result` (`✓ std3`). ∎

*Resolves.* `Problems/rakic-2026-theorem-3-19-ring-extension` (refuted) by `D5/S3/ArithUnits/RakicTheorem319RingExtension.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"rakic-2026-theorem-3-19-ring-extension","declaration_gid":"D5/S3/ArithUnits/RakicTheorem319RingExtension.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Dragan S. Rakić (2026). *A square analogue of the diamond order and a unified approach to the plus order*. DOI: [10.48550/arXiv.2611.34245](https://doi.org/10.48550/arXiv.2611.34245). URL: <https://arxiv.org/pdf/2611.34245v1#page=11>.

*Commentary.*

Take the ring of upper triangular 3 by 3 matrices over the field with two elements. Put a = diag(1,0,0), b = diag(1,1,0) and c = b + E13, where E13 has its only nonzero entry in row 1, column 3. Select the inverses 0, a and c at 0, a and b respectively, and the ordinary inverse at every unit. The selection is empty elsewhere.

Zero compares to every element. A comparison whose first element is a unit forces equality. In a chain with first element b, the space comparison excludes 0 and a as middle elements. The remaining nontrivial case is a below b below z. Then czc = c gives z11 = 1, so aza = a, and the two principal ideal comparisons compose.

The plus comparisons a below b and b below 1 hold, and b differs from 1. A minus-order comparison of a to c would require aha = a and ha = hc. The first equation forces h11 = 1, while the second equates the (1,3) entries 0 and 1.

## References

- Truth anchor: `D5/S3/ArithUnits/RakicTheorem319RingExtension.claim`
- Truth anchor: `D5/S3/ArithUnits/RakicTheorem319RingExtension.result`
- Dependency: [D5/S3/ArithUnits/RakicTheorem213RingExtension](RakicTheorem213RingExtension.md)
