# Hardin's A185766 recurrence

## Abstract

The seven-column trace-avoiding binary-array counts satisfy Hardin's order-14 recurrence.

**Definition 1.1 (Binary arrays).**

$$\forall n \in \mathrm{Nat},\; \operatorname{BinaryArray}\left(n\right) = \operatorname{Matrix}\left(\operatorname{Fin}\left(n + 1\right), \operatorname{Fin}\left(7\right), \operatorname{Fin}\left(2\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.BinaryArray` (`✓ std3`).

*Citation.* R. H. Hardin (2011). *OEIS A185766, seven-column trace-avoiding binary arrays*. URL: <https://oeis.org/A185766>.

*Commentary.*

The OEIS A185766 NAME field states verbatim: Number of (n+1)X7 binary arrays with no 2X2 subblock trace equal to any horizontal or vertical neighbor 2X2 subblock trace. Rows and columns are labeled, with open boundaries. BinaryArray n is a Matrix with row index Fin (n+1), column index Fin 7, and entry type Fin 2.

**Definition 1.2 (Block trace).**

$$\forall n \in \mathrm{Nat},\; \forall A \in \operatorname{BinaryArray}\left(n\right),\; \forall i \in \operatorname{Fin}\left(n\right),\; \forall j \in \operatorname{Fin}\left(6\right),\; \operatorname{blockTrace}\left(A, i, j\right) = (\mathrm{Nat}.\mathrm{cast}\left(\operatorname{val}\left(\operatorname{A}\left(\operatorname{castSucc}\left(i\right), \operatorname{castSucc}\left(j\right)\right)\right)\right) : \mathrm{Int}) + (\mathrm{Nat}.\mathrm{cast}\left(\operatorname{val}\left(\operatorname{A}\left(\operatorname{succ}\left(i\right), \operatorname{succ}\left(j\right)\right)\right)\right) : \mathrm{Int})$$

*Formalization.* `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.blockTrace` (`✓ std3`).

*Citation.* R. H. Hardin (2011). *OEIS A185766, seven-column trace-avoiding binary arrays*. URL: <https://oeis.org/A185766>.

*Commentary.*

The trace of a contiguous two-by-two block is the sum of its main diagonal entries. The val values of its two binary entries are cast from Nat to Int before addition.

**Definition 1.3 (Trace avoidance).**

$$\forall n \in \mathrm{Nat},\; \forall A \in \operatorname{BinaryArray}\left(n\right),\; \operatorname{Admissible}\left(A\right) \Leftrightarrow \left((\forall i \in \operatorname{Fin}\left(n\right),\; \forall j \in \operatorname{Fin}\left(5\right),\; \operatorname{blockTrace}\left(A, i, \operatorname{castSucc}\left(j\right)\right) \ne \operatorname{blockTrace}\left(A, i, \operatorname{succ}\left(j\right)\right)) \land (\forall i \in \operatorname{Fin}\left(n\right),\; \forall k \in \operatorname{Fin}\left(n\right),\; \forall j \in \operatorname{Fin}\left(6\right),\; \operatorname{val}\left(i\right) + 1 = \operatorname{val}\left(k\right) \Rightarrow \operatorname{blockTrace}\left(A, i, j\right) \ne \operatorname{blockTrace}\left(A, k, j\right))\right)$$

*Formalization.* `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.Admissible` (`✓ std3`).

*Citation.* R. H. Hardin (2011). *OEIS A185766, seven-column trace-avoiding binary arrays*. URL: <https://oeis.org/A185766>.

*Commentary.*

An array is admissible when horizontally and vertically neighboring block traces differ. The vertical condition compares precisely the consecutive row origins i and k.

**Definition 1.4 (The count).**

$$\forall n \in \mathrm{Nat},\; \operatorname{a}\left(n\right) = (\mathrm{Nat}.\mathrm{cast}\left(\mathrm{Nat}.\mathrm{card}\left(\{A : \operatorname{BinaryArray}\left(n\right) // \operatorname{Admissible}\left(A\right)\}\right)\right) : \mathrm{Int})$$

*Formalization.* `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.a` (`✓ std3`).

*Citation.* R. H. Hardin (2011). *OEIS A185766, seven-column trace-avoiding binary arrays*. URL: <https://oeis.org/A185766>.

*Commentary.*

The count is Nat.card of the subtype of admissible arrays, cast into Int.

**Definition 1.5 (The printed recurrence).**

$$\mathrm{claim} \Leftrightarrow \left(\forall n \in \mathrm{Nat},\; 19 \le n \Rightarrow \operatorname{a}\left(n\right) = \operatorname{a}\left(n - 1\right) + 54 \cdot \operatorname{a}\left(n - 2\right) + 60 \cdot \operatorname{a}\left(n - 3\right) - 400 \cdot \operatorname{a}\left(n - 4\right) - 155 \cdot \operatorname{a}\left(n - 5\right) + 924 \cdot \operatorname{a}\left(n - 6\right) - 1220 \cdot \operatorname{a}\left(n - 7\right) - 76 \cdot \operatorname{a}\left(n - 8\right) + 1725 \cdot \operatorname{a}\left(n - 9\right) - 642 \cdot \operatorname{a}\left(n - 10\right) - 412 \cdot \operatorname{a}\left(n - 11\right) - 88 \cdot \operatorname{a}\left(n - 12\right) + 100 \cdot \operatorname{a}\left(n - 13\right) + 40 \cdot \operatorname{a}\left(n - 14\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.claim` (`✓ std3`).

*Citation.* R. H. Hardin (2011). *OEIS A185766, seven-column trace-avoiding binary arrays*. URL: <https://oeis.org/A185766>.

*Commentary.*

The OEIS A185766 FORMULA field states verbatim: `Empirical: a(n)=a(n-1)+54*a(n-2)+60*a(n-3)-400*a(n-4)-155*a(n-5)+924*a(n-6)-1220*a(n-7)-76*a(n-8)+1725*a(n-9)-642*a(n-10)-412*a(n-11)-88*a(n-12)+100*a(n-13)+40*a(n-14) for n>18` The indices are natural numbers and all signed arithmetic is in Int. The bound n>18 is expressed as 19 ≤ n.

**Theorem 1.6 (The recurrence is proved).**

$$\forall n \in \mathrm{Nat},\; 19 \le n \Rightarrow \operatorname{a}\left(n\right) = \operatorname{a}\left(n - 1\right) + 54 \cdot \operatorname{a}\left(n - 2\right) + 60 \cdot \operatorname{a}\left(n - 3\right) - 400 \cdot \operatorname{a}\left(n - 4\right) - 155 \cdot \operatorname{a}\left(n - 5\right) + 924 \cdot \operatorname{a}\left(n - 6\right) - 1220 \cdot \operatorname{a}\left(n - 7\right) - 76 \cdot \operatorname{a}\left(n - 8\right) + 1725 \cdot \operatorname{a}\left(n - 9\right) - 642 \cdot \operatorname{a}\left(n - 10\right) - 412 \cdot \operatorname{a}\left(n - 11\right) - 88 \cdot \operatorname{a}\left(n - 12\right) + 100 \cdot \operatorname{a}\left(n - 13\right) + 40 \cdot \operatorname{a}\left(n - 14\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.result` (`✓ std3`). ∎

*Resolves.* `Problems/hardin185766` (proved) by `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hardin185766","declaration_gid":"D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin (2011). *OEIS A185766, seven-column trace-avoiding binary arrays*. URL: <https://oeis.org/A185766>.

*Commentary.*

Overlapping row pairs encode the literal arrays. Their continuation counts descend to 103 classes because every pair in a class has the same multiset of outgoing classes. Initial class multiplicities recover the literal count. Linearity extends the vector recurrence from n = 21, and scalar identities give the cases n = 19 and n = 20.

## References

- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.Admissible`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.BinaryArray`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.a`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.blockTrace`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.claim`
- Truth anchor: `D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinA185766Recurrence.result`
