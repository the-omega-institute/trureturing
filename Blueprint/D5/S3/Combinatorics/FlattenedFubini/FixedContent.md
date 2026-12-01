# Fixed content with weak ascents

## Abstract

The exact fixed-content run counts for weak ascents and strictly increasing leaders.

Question (5) of Barrese, Elder, Harris and Simpson asks for the sharp upper bound. Take any nonempty ordered content with positive multiplicities. The index i represents the i-th occupied rank, counted from one. Its displayed competition rank is one plus the sum of the multiplicities of all smaller labels.

A weak-ascent run is a maximal nondecreasing contiguous block. Its leader is its first entry. Write W(a,r) for existence of a nonempty competition ranking of reduced content a with r such runs and strictly increasing leaders. Write F(a,r) for the numerical test on the right below.

**Theorem 1.1 (Exact test for weak-ascent runs).**

$$W\left(a, r\right) \iff 1 \leq r \leq m \land (\forall t, 2 \leq t \leq r \implies 2(r-t)+1 \leq A_{t})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/FixedContent.competition_attains_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kenny Barrese, Jennifer Elder, Pamela E. Harris, Anthony Simpson (2026). *Enumerating flat Fubini rankings*. DOI: [10.26493/2590-9770.1883.9e1](https://doi.org/10.26493/2590-9770.1883.9e1). URL: <https://adam-journal.eu/index.php/ADAM/article/download/1883/1715>.

*Commentary.*

Here A_t is the sum of the multiplicities of labels i strictly greater than t. The criterion applies to every natural r and every positive multiplicity function on the ordered alphabet. The ends of runs preceding the leaders from t onward are distinct positions, and their labels are all strictly above t. There are also r-t later leaders above t. For the converse reserve one occurrence of each of the first r labels. Hall matching assigns a distinct remaining occurrence above the next leader to each junction. Sorting the blocks preserves the strict descents, and all unused occurrences can go in the first block.

**Theorem 1.2 (Sharp upper bound and all intermediate counts).**

$$\exists R, F\left(a, R\right) \land (\forall s, F\left(a, s\right) \implies s \leq R) \land (\forall s, W\left(a, s\right) \iff 1 \leq s \leq R)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FlattenedFubini/FixedContent.competition_run_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kenny Barrese, Jennifer Elder, Pamela E. Harris, Anthony Simpson (2026). *Enumerating flat Fubini rankings*. DOI: [10.26493/2590-9770.1883.9e1](https://doi.org/10.26493/2590-9770.1883.9e1). URL: <https://adam-journal.eu/index.php/ADAM/article/download/1883/1715>.

*Commentary.*

The alphabet size m is positive. One run is always feasible and decreasing a positive candidate count preserves every remaining inequality. The greatest passing count R is the minimum of m and the values t-1+floor((A_t+1)/2) for 2 <= t <= m. When t exceeds a proposed count its corresponding upper bound is automatic.

## References

- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/FixedContent.competition_attains_iff`
- Truth anchor: `D5/S3/Combinatorics/FlattenedFubini/FixedContent.competition_run_spectrum`
