# Translation data over large finite fields

## Abstract

Four trace constraints give a four-element subgroup whose norm arc is disjoint from its unit translate.

**Definition 1.1 (Obstruction).**

$$\forall F\in \operatorname{CharTwoFields}, \forall s, h\in F, \operatorname{obstruction}\left(s, h\right)=\operatorname{tr}\left(h/(1+s)^{2}\right)\in GF\left(2\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.obstruction` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Normalize the smaller norm by the square of the relative-trace candidate.

**Definition 1.2 (Is Translation Certificate).**

$$\forall F\in \operatorname{CharTwoFields}, \forall a, b\in F, \operatorname{IsTranslationCertificate}\left(a, b\right) \Leftrightarrow (\operatorname{finsetCard}\left(\operatorname{spanPair}\left(a, b\right)\right)=4 \land (\forall h\in \operatorname{spanPair}\left(a, b\right), \forall k\in \operatorname{spanPair}\left(a, b\right), 1+h+k\neq 0 \land \operatorname{obstruction}\left(h+k, h\right)=0))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.IsTranslationCertificate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The span has four distinct elements and every pair satisfies the nonvanishing and trace conditions.

**Theorem 1.3 (Exists translation certificate large).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, 65536\le \operatorname{fintypeCard}\left(F\right) \Rightarrow (\exists a, b\in F, \operatorname{IsTranslationCertificate}\left(a, b\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.exists_translation_certificate_large` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand the four trace indicators into sixteen character sums. A lower bound on their common solutions leaves a choice after excluding the degenerate generators.

**Definition 1.4 (Span Pair).**

$$\forall F\in \operatorname{Fields}, \forall a, b\in F, \operatorname{spanPair}\left(a, b\right)\in \operatorname{Finsets}\left(F\right) \land \operatorname{spanPair}\left(a, b\right)=\{0, a, b, a+b\}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.spanPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The braces form a finite set in F. Repeated entries are counted once.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.IsTranslationCertificate`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.exists_translation_certificate_large`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.obstruction`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/TranslationExistence.spanPair`
- Dependency: [D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums](CharacterSums.md)
