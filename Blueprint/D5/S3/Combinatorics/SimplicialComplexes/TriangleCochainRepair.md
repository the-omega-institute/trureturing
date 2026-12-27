# Repairing a function on triangles by a function on edges

## Abstract

Counting the ordered tetrahedra on which the coboundary of a function on ordered triangles is nonzero, and repairing the function by a function on edges.

The letter V stands for a set of vertices, A for a commutative group, e for functions from ordered pairs of vertices to A, and F for functions from ordered triples of vertices to A. The entries of pairs, triples and quadruples may repeat. The coboundary d e is a function on ordered triples and d F a function on ordered quadruples. They are given by the first theorem.

The function at(r, F) has the value F(r, i, j) at (i, j). The number errors(F, e) counts the triples at which F differs from d e, and defects(F) counts the quadruples at which d F is not 0. The Lean statement takes these numbers as hypotheses of the form that exactly n triples or quadruples have a property. The last theorem says that the numbers exist.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The two coboundaries with alternating signs).**

$${(\forall e, i, j, k, {(d e)}\left(i, j, k\right) = \operatorname{e}\left(j, k\right) - \operatorname{e}\left(i, k\right) + \operatorname{e}\left(i, j\right))} \land {(\forall F, r, i, j, k, {(d F)}\left(r, i, j, k\right) = \operatorname{F}\left(i, j, k\right) - \operatorname{F}\left(r, j, k\right) + \operatorname{F}\left(r, i, k\right) - \operatorname{F}\left(r, i, j\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SimplicialComplexes/TriangleCochainRepair.alternating_signs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The vertices may be infinite in number. The library defines the coboundaries with the terms in another order.

The clauses are Omega.SimplicialCoboundary.d1_eq_alternating and d2_eq_alternating.

**Theorem 1.2 (Defects count the errors of all repairs read off at a vertex).**

$$\left(\operatorname{finite}\left(V\right) \land 0 < \operatorname{size}\left(V\right)\right) \Rightarrow {(\forall F, \left(\left(\sum_{r} \operatorname{errors}\left(F, \operatorname{at}\left(r, F\right)\right) = \operatorname{defects}\left(F\right) \land {(\exists r, \operatorname{size}\left(V\right) \cdot \operatorname{errors}\left(F, \operatorname{at}\left(r, F\right)\right) \le \operatorname{defects}\left(F\right))}\right) \land {(\forall e, \operatorname{defects}\left(F\right) \le 4 \cdot \operatorname{size}\left(V\right) \cdot \operatorname{errors}\left(F, e\right))}\right) \land \left({(d F)} = 0 \Leftrightarrow {(\exists e, F = {(d e)})}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SimplicialComplexes/TriangleCochainRepair.defect_count_and_repair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum runs over all vertices. The second clause follows from it, because some vertex has at most the average number of errors. The third clause says that no function on edges repairs F with fewer than defects(F) / (4 size(V)) errors.

The last clause also holds for an infinite set with a chosen vertex. That case is the theorem d2_eq_zero_iff in the module on simplicial exactness.

This is Omega.SimplicialCoboundary.tetra_defects_incidence_repair_and_exactness.

**Theorem 1.3 (The numbers of errors and defects exist).**

$$\left(\operatorname{finite}\left(V\right) \land \operatorname{zeroTest}\left(A\right)\right) \Rightarrow {(\forall F, \left({(\forall r, \operatorname{isNumber}\left(\operatorname{errors}\left(F, \operatorname{at}\left(r, F\right)\right)\right))} \land {(\forall e, \operatorname{isNumber}\left(\operatorname{errors}\left(F, e\right)\right))}\right) \land \operatorname{isNumber}\left(\operatorname{defects}\left(F\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SimplicialComplexes/TriangleCochainRepair.counts_exist` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here finite(V) includes a Boolean equality test for the vertices, zeroTest(A) says that every element of A is 0 or not 0, and isNumber says that exactly n triples or quadruples are counted for some n. The set of vertices may be empty.

This is Omega.SimplicialCoboundary.exists_repair_counts.

## References

- Truth anchor: `D5/S3/Combinatorics/SimplicialComplexes/TriangleCochainRepair.alternating_signs`
- Truth anchor: `D5/S3/Combinatorics/SimplicialComplexes/TriangleCochainRepair.counts_exist`
- Truth anchor: `D5/S3/Combinatorics/SimplicialComplexes/TriangleCochainRepair.defect_count_and_repair`
