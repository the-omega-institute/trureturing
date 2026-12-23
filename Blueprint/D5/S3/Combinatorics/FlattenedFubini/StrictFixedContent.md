# Fixed content with strict ascents

## Abstract

The sharp fixed-content interval for strict ascents and strictly increasing leaders.

Question (6) of Barrese, Elder, Harris and Simpson asks for both extrema. Take m positive and every multiplicity positive. Index occupied ranks from one. A run is a maximal strictly increasing contiguous block, so equality at a junction starts a new run. Its leader is its first entry.

Write S(a,r) for existence of a nonempty competition ranking of reduced content a with r such runs and strictly increasing leaders. Let M be the largest multiplicity. Let T(a,r) be the right-hand numerical test below with the content admissibility condition removed. Here B_t counts all occurrences of labels i at least t.

**Theorem 1.1 (Exact test for strict-ascent runs).**

$$S\left(a, r\right) \iff (\forall i, a_{i} \leq i) \land M \leq r \leq m \land (\forall t, 2 \leq t \leq r \implies 2(r-t+1) \leq B_{t})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/StrictFixedContent.realizable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kenny Barrese, Jennifer Elder, Pamela E. Harris, Anthony Simpson (2026). *Enumerating flat Fubini rankings*. DOI: [10.26493/2590-9770.1883.9e1](https://doi.org/10.26493/2590-9770.1883.9e1). URL: <https://adam-journal.eu/index.php/ADAM/article/download/1883/1715>.

*Commentary.*

The label i occurs in at most i rows because leaders are distinct and never exceed any entry of their row. It occurs at most once per row. From threshold t onward the leader positions and the preceding endpoint positions are distinct, even if their values coincide. To construct the rows reserve the first r labels as leaders. Nested Hall matching supplies endpoints at least as large as the next leader. Complete each label to its multiplicity in unused eligible rows and sort each row strictly.

**Theorem 1.2 (The sharp interval for admissible content).**

$$\exists R, T\left(a, R\right) \land (\forall s, T\left(a, s\right) \implies s \leq R) \land S\left(a, R\right) \land (\forall s, S\left(a, s\right) \iff M \leq s \leq R)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/StrictFixedContent.fixed_content_run_extrema` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kenny Barrese, Jennifer Elder, Pamela E. Harris, Anthony Simpson (2026). *Enumerating flat Fubini rankings*. DOI: [10.26493/2590-9770.1883.9e1](https://doi.org/10.26493/2590-9770.1883.9e1). URL: <https://adam-journal.eu/index.php/ADAM/article/download/1883/1715>.

*Commentary.*

Assume every a_i is at most i. A label of multiplicity M has index at least M, which supplies the occurrences needed for the threshold test at M. Among candidates at least M the test is downward closed. The largest passing R is the minimum of m and the values t-1+floor(B_t/2) for 2 <= t <= m. Theorem 3.2 of Run polynomials of strictly flattened Fubini rankings, in the manuscript published under the GitHub account xieboyan1, gives the same interval.

## References

- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/StrictFixedContent.fixed_content_run_extrema`
- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/StrictFixedContent.realizable_iff`
- Dependency: [D5/S3/Combinatorics/FlattenedFubini/FixedContent](FixedContent.md)
