# Transitivity of a singleton g-plus relation

## Abstract

The necessity implication of Rakić's singleton g-plus transitivity criterion fails over unital associative rings.

**Definition 1.1 (The space preorder).**

$$\forall (R: \operatorname{Type}*) [\operatorname{Ring}\left(R\right)] (x y: R), \operatorname{SpaceLE}\left(x, y\right) \iff ((\exists (r: R), x = y \cdot r) \land (\exists (l: R), x = l \cdot y))$$

*Formalization.* `D5/S3/ArithUnits/RakicTheorem319RingExtension.SpaceLE` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dragan S. Rakić (2026). *A square analogue of the diamond order and a unified approach to the plus order*. DOI: [10.48550/arXiv.2611.34245](https://doi.org/10.48550/arXiv.2611.34245). URL: <https://arxiv.org/pdf/2611.34245v1#page=11>.

*Commentary.*

The ring space preorder requires membership in both principal ideals yR and Ry.

**Definition 1.2 (Reflexive inverse selection).**

$$\forall (R: \operatorname{Type}*) [\operatorname{Ring}\left(R\right)] (g: R \to \operatorname{Option}\left(R\right)), \operatorname{ReflexiveSelection}\left(g\right) \iff (\forall (x u: R), g\left(x\right) = \operatorname{some}\left(u\right) \to x \cdot u \cdot x = x \land u \cdot x \cdot u = u)$$

*Formalization.* `D5/S3/ArithUnits/RakicTheorem319RingExtension.ReflexiveSelection` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dragan S. Rakić (2026). *A square analogue of the diamond order and a unified approach to the plus order*. DOI: [10.48550/arXiv.2611.34245](https://doi.org/10.48550/arXiv.2611.34245). URL: <https://arxiv.org/pdf/2611.34245v1#page=11>.

*Commentary.*

An optional value at x is a single inverse satisfying both reflexive inverse identities.

**Definition 1.3 (Support of the selection).**

$$\forall (R: \operatorname{Type}*) [\operatorname{Ring}\left(R\right)] (g: R \to \operatorname{Option}\left(R\right)) (x: R), \operatorname{Supported}\left(g, x\right) \iff (\exists (u: R), g\left(x\right) = \operatorname{some}\left(u\right))$$

*Formalization.* `D5/S3/ArithUnits/RakicTheorem319RingExtension.Supported` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dragan S. Rakić (2026). *A square analogue of the diamond order and a unified approach to the plus order*. DOI: [10.48550/arXiv.2611.34245](https://doi.org/10.48550/arXiv.2611.34245). URL: <https://arxiv.org/pdf/2611.34245v1#page=11>.

*Commentary.*

The support consists of the elements with a selected value.

**Definition 1.4 (The g-plus relation).**

$$\forall (R: \operatorname{Type}*) [\operatorname{Ring}\left(R\right)] (g: R \to \operatorname{Option}\left(R\right)) (x y: R), \operatorname{Plus}\left(g, x, y\right) \iff (\operatorname{SpaceLE}\left(x, y\right) \land (\exists (u: R), g\left(x\right) = \operatorname{some}\left(u\right) \land x = x \cdot u \cdot y \cdot u \cdot x))$$

*Formalization.* `D5/S3/ArithUnits/RakicTheorem319RingExtension.Plus` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dragan S. Rakić (2026). *A square analogue of the diamond order and a unified approach to the plus order*. DOI: [10.48550/arXiv.2611.34245](https://doi.org/10.48550/arXiv.2611.34245). URL: <https://arxiv.org/pdf/2611.34245v1#page=11>.

*Commentary.*

The sandwich equation is the one in Definition 3.7. For a reflexive selection it is equivalent to uyu = u for the selected value u.

**Definition 1.5 (The strong g-plus relation).**

$$\forall (R: \operatorname{Type}*) [\operatorname{Ring}\left(R\right)] (g: R \to \operatorname{Option}\left(R\right)) (x y: R), \operatorname{StrongPlus}\left(g, x, y\right) \iff (\operatorname{SpaceLE}\left(x, y\right) \land (\exists (u v: R), g\left(x\right) = \operatorname{some}\left(u\right) \land g\left(y\right) = \operatorname{some}\left(v\right) \land \operatorname{MinusOrder}\left(u, v\right)))$$

*Formalization.* `D5/S3/ArithUnits/RakicTheorem319RingExtension.StrongPlus` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dragan S. Rakić (2026). *A square analogue of the diamond order and a unified approach to the plus order*. DOI: [10.48550/arXiv.2611.34245](https://doi.org/10.48550/arXiv.2611.34245). URL: <https://arxiv.org/pdf/2611.34245v1#page=11>.

*Commentary.*

The selected inverses are compared by the two-sided minus order. Some h must satisfy uhu = u, hu = hv and uh = vh.

**Definition 1.6 (Necessity implication over rings).**

$$\forall (R: \operatorname{Type}) [\operatorname{Ring}\left(R\right)] (g: R \to \operatorname{Option}\left(R\right)), \operatorname{ReflexiveSelection}\left(g\right) \to (\forall (x y z: R), \operatorname{Plus}\left(g, x, y\right) \to \operatorname{Plus}\left(g, y, z\right) \to \operatorname{Plus}\left(g, x, z\right)) \to \forall (a b: R), \operatorname{Supported}\left(g, a\right) \to \operatorname{Supported}\left(g, b\right) \to \operatorname{Plus}\left(g, a, b\right) \to (\exists (z: R), z \neq b \land \operatorname{Plus}\left(g, b, z\right)) \to \operatorname{StrongPlus}\left(g, a, b\right)$$

*Formalization.* `D5/S3/ArithUnits/RakicTheorem319RingExtension.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Dragan S. Rakić (2026). *A square analogue of the diamond order and a unified approach to the plus order*. DOI: [10.48550/arXiv.2611.34245](https://doi.org/10.48550/arXiv.2611.34245). URL: <https://arxiv.org/pdf/2611.34245v1#page=11>.

*Commentary.*

Theorem 3.19 concerns full complex matrix spaces. Section 4 asks which results extend to rings. The ring claim is the necessity implication of (3.4) with the space preorder defined by the two principal ideals.

Transitivity quantifies over all triples of ring elements. The distinct successor z ranges over the whole ring. The conclusion in (3.4) concerns supported a and b.

**Theorem 1.7 (Upper triangular counterexample).**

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

- Truth anchor: `D5/S3/ArithUnits/RakicTheorem319RingExtension.Plus`
- Truth anchor: `D5/S3/ArithUnits/RakicTheorem319RingExtension.ReflexiveSelection`
- Truth anchor: `D5/S3/ArithUnits/RakicTheorem319RingExtension.SpaceLE`
- Truth anchor: `D5/S3/ArithUnits/RakicTheorem319RingExtension.StrongPlus`
- Truth anchor: `D5/S3/ArithUnits/RakicTheorem319RingExtension.Supported`
- Truth anchor: `D5/S3/ArithUnits/RakicTheorem319RingExtension.claim`
- Truth anchor: `D5/S3/ArithUnits/RakicTheorem319RingExtension.result`
- Dependency: [D5/S3/ArithUnits/RakicTheorem213RingExtension](RakicTheorem213RingExtension.md)
