# UMEL-shellability implies total nonnegativity of the dual Whitney matrix

## Abstract

The dual of a UMEL-shellable poset has a totally nonnegative Whitney matrix.

**Theorem 1.1 (Forward implication of Question 8.9).**

Lean statement: `D5/S3/Combinatorics/Poset/UMEL/DualWhitneyTotalNonnegativity.umel_dual_tn`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/UMEL/DualWhitneyTotalNonnegativity.umel_dual_tn` (`✓ std3`). ∎

*Resolves.* `Problems/coron-ferroni-li-2025-question-8-9-forward` (proved) by `D5/S3/Combinatorics/Poset/UMEL/DualWhitneyTotalNonnegativity.umel_dual_tn`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"coron-ferroni-li-2025-question-8-9-forward","declaration_gid":"D5/S3/Combinatorics/Poset/UMEL/DualWhitneyTotalNonnegativity.umel_dual_tn","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Basile Coron, Luis Ferroni, and Shiyue Li (2025). *Chow polynomials of rank-uniform labeled posets*. URL: <https://arxiv.org/abs/2511.13819v2>.

*Acknowledgement.* Petter Brändén and Leonardo Saud Maia Leite (2025). *Totally nonnegative matrices, chain enumeration and zeros of polynomials*. URL: <https://arxiv.org/abs/2412.06595v3>.

*Commentary.*

Let P be a finite bounded graded poset admitting a UMEL cover labeling by a linearly ordered set. Its order dual, graded by the height of P minus the original rank, is lower rank uniform and its lower Whitney matrix has nonnegative minors of every size.

Column r of the path network records the distinct outgoing labels at rank r. A cover with one-based index i leaves at height i−1 and lands at the number of strict descents. Its weight is the number of covers carrying index i. The next index must exceed that landing height, which allows equal consecutive labels in the original ordering. Counting paths agrees with counting rising saturated chains. EL uniqueness counts one chain per endpoint.

For paths from height zero in their source columns to the top of their sink columns, monotonicity of descent counts forces a shared vertex when strictly ordered source columns have oppositely ordered sink columns. The signed weighted Lindström–Gessel–Viennot formula then expresses each minor as a sum of nonnegative weights of identity matchings. Reverse both rank axes to obtain the lower Whitney matrix of the order dual. Reversing both selected index lists preserves the minor determinant.

For the lattice of flats of a matroid in Question 8.8, the same implication applies whenever the lattice is UMEL-shellable.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/UMEL/DualWhitneyTotalNonnegativity.umel_dual_tn`
- Dependency: [D5/S3/Combinatorics/Poset/UMEL/RankGrid](RankGrid.md)
- Dependency: [D5/S3/Combinatorics/Poset/UMEL/Shellability](Shellability.md)
