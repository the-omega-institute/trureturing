# Translation data over large finite fields

## Abstract

Four trace constraints give a four-element subgroup whose norm arc is disjoint from its unit translate.

**Definition 1.1 (Obstruction).**

$$\forall s,h\in F,{\operatorname{obstruction}} (s,h)={\operatorname{tr}} (h/(1+s)^{2})$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.obstruction` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Normalize the smaller norm by the square of the relative-trace candidate.

**Definition 1.2 (Is Translation Certificate).**

$$\forall a,b\in F,{\operatorname{IsTranslationCertificate}} (a,b)\Leftrightarrow ({\operatorname{card}} ({\operatorname{spanPair}} (a,b))=4\land \forall h\in {\operatorname{spanPair}} (a,b),\forall k\in {\operatorname{spanPair}} (a,b),1+h+k\neq 0\land {\operatorname{obstruction}} (h+k,h)=0)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.IsTranslationCertificate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The span has four distinct elements and every pair satisfies the nonvanishing and trace conditions.

**Theorem 1.3 (Exists translation certificate large).**

$$65536\le {\operatorname{card}} (F)\Rightarrow \exists a,b\in F,{\operatorname{IsTranslationCertificate}} (a,b)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.exists_translation_certificate_large` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand the four trace indicators into sixteen character sums. A lower bound on their common solutions leaves a choice after excluding the degenerate generators.

**Definition 1.4 (Span Pair).**

$$\forall a,b\in F,{\operatorname{spanPair}} (a,b)=\{0,a,b,a+b\}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.spanPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two generators determine four candidate subgroup elements.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.IsTranslationCertificate`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.exists_translation_certificate_large`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.obstruction`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.spanPair`
- Dependency: [D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums](CharacterSums.md)
