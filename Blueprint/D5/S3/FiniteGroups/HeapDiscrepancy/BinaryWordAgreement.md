# Binary words, the sum x - y + z and exclusive or

## Abstract

How many triples of binary words a labeling carries from x - y + z modulo a power of two to bitwise exclusive or, with bounds along towers of compatible labelings.

A word of width m writes a number below 2 ^ m. A labeling q gives every word of width m a word of width m. count(q) is the number of ordered triples (x, y, z) of words for which the label of x - y + z modulo 2 ^ m is the bitwise exclusive or of the labels of x, y and z.

A labeling Q of the words with one more bit lifts q when dropping the highest bit commutes with labeling. It separates fibers when two words that differ only in the highest bit always have different labels. The letters i and m stand for natural numbers.

**Theorem 1.1 (The count of the identity labeling).**

$${(\forall m, \operatorname{count}\left(\operatorname{identity}\left(m + 1\right)\right) = 8 \cdot 6^{m})}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryWordAgreement.identity_labeling_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

identity(m + 1) labels every word of width m + 1 by itself.

This is Omega.HeapAgreement.agreementCount_digits.

**Theorem 1.2 (Bounds along two lifts).**

$${(\forall m, q, Q, R, \left(\left(\left(\operatorname{lifts}\left(Q, q\right) \land \operatorname{lifts}\left(R, Q\right)\right) \land \operatorname{separates}\left(Q\right)\right) \land \operatorname{separates}\left(R\right)\right) \Rightarrow \left(2 \cdot \operatorname{count}\left(Q\right) + 32 \cdot \left(2 \cdot \left(2^{m}\right)^{2} - 2^{m}\right) \le \operatorname{count}\left(R\right) \land \operatorname{count}\left(R\right) \le 6 \cdot \operatorname{count}\left(Q\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryWordAgreement.two_lift_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

q labels words of width m, so Q labels words of width m + 1 and R labels words of width m + 2. The difference in the lower bound is not truncated, because 2 ^ m is at least 1.

This is Omega.HeapAgreement.agreementCount_succ_bounds.

**Theorem 1.3 (The count of a labeling of four words).**

$${(\forall q, \operatorname{count}\left(q\right) = 32 + 8 \cdot \operatorname{same}\left(\operatorname{q}\left(0\right), \operatorname{q}\left(2\right)\right) + 8 \cdot \operatorname{same}\left(\operatorname{q}\left(1\right), \operatorname{q}\left(3\right)\right) + 16 \cdot \operatorname{same}\left(\operatorname{q}\left(3\right), \operatorname{xor}\left(\operatorname{q}\left(0\right), \operatorname{q}\left(1\right), \operatorname{q}\left(2\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryWordAgreement.four_label_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

q labels the four words of width two, written as the numbers 0, 1, 2 and 3. The number same(u, w) is 1 when the words u and w are equal and 0 otherwise.

This is Omega.HeapAgreement.agreementCount_width_two and Omega.HeapAgreement.fourScore_eq.

**Theorem 1.4 (A lift to width three has a determined count).**

$${(\forall q, Q, \left(\left(\operatorname{width}\left(q\right) = 2 \land \operatorname{lifts}\left(Q, q\right)\right) \land \operatorname{separates}\left(Q\right)\right) \Rightarrow \operatorname{count}\left(Q\right) = 4 \cdot \operatorname{count}\left(q\right) + 96)}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryWordAgreement.lift_to_width_three_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The labeling q is arbitrary. All lifts of q that separate fibers have the same count.

This is Omega.HeapAgreement.agreementCount_width_three.

**Theorem 1.5 (Towers of lifts have at most the count of the identity).**

$${(\forall m, q, \left(\left(2 \le m + 1 \Rightarrow \left(\operatorname{q}\left(2, 0\right) \ne \operatorname{q}\left(2, 2\right) \lor \operatorname{q}\left(2, 1\right) \ne \operatorname{q}\left(2, 3\right)\right)\right) \land {(\forall i, \left(2 \le i \land i \le m\right) \Rightarrow \left(\operatorname{lifts}\left(\operatorname{q}\left(i + 1\right), \operatorname{q}\left(i\right)\right) \land \operatorname{separates}\left(\operatorname{q}\left(i + 1\right)\right)\right))}\right) \Rightarrow \operatorname{count}\left(\operatorname{q}\left(m + 1\right)\right) \le 8 \cdot 6^{m})}$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryWordAgreement.tower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

q gives a labeling q(i) at every width i up to m + 1, and q(2, x) is the label of the word x of width two. The first condition says that the words 0 and 2 or the words 1 and 3 have different labels. The labelings of width 0 and 1 are arbitrary. By the first theorem the identity labelings attain the bound.

This is Omega.HeapAgreement.agreementCount_prefix_le.

## References

- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryWordAgreement.four_label_count`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryWordAgreement.identity_labeling_count`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryWordAgreement.lift_to_width_three_count`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryWordAgreement.tower_bound`
- Truth anchor: `D5/S3/FiniteGroups/HeapDiscrepancy/BinaryWordAgreement.two_lift_bounds`
