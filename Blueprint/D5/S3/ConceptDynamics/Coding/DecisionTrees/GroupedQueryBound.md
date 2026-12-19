# Grouped Adaptive Membership Queries

## Abstract

Bounds for singleton identification by adaptive membership queries with grouped positive slices.

**Definition 1.1 (Decision tree).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.Tree`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.Tree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A depth-zero tree is a leaf. A positive-depth tree has a query label and two subtrees of the preceding depth, one for a negative response and one for a positive response.

**Definition 1.2 (Pathwise non-repetition).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.valid`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.valid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given a set of previously asked queries, the current query must be outside that set and both subtrees must be valid after inserting the current query.

**Definition 1.3 (Singleton leaf count).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.solved`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.solved` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An object's positive queries are represented by finite sets P(q) of objects. At a leaf the score is one exactly when the current candidate set has one element. At a node add the scores of the subtrees on the candidate set minus P(q) and intersected with P(q).

**Theorem 1.4 (Candidate cardinality bound).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.solved_le_card`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.solved_le_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every tree and finite candidate set, its singleton leaf count is at most the candidate cardinality.

The two child candidate sets partition the parent, and induction on the tree adds their cardinality bounds.

**Definition 1.5 (Sparse triple intersections).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.TripleSparse`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.TripleSparse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The positive sets of three pairwise distinct queries have at most one common object.

**Theorem 1.6 (Continuation after two positive responses).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.double_positive`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.double_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose distinct previously asked queries p and r are positive throughout the candidate set. Under triple sparsity and pathwise non-repetition, a depth-d continuation identifies at most d+1 objects. If the candidate set has more than d+1 elements, it identifies at most d.

Every new positive branch has at most one candidate. Induct down the negative branch. A candidate count exceeding d+1 remains too large for the corresponding singleton terminal contribution.

**Definition 1.7 (Surviving negative history).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.remaining`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.remaining` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

From a finite candidate set retain precisely the objects outside every positive set indexed by the negative query set.

**Definition 1.8 (Grouped incidence profile).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.Profile`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.Profile` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every query p, the distinguished queries big(p) exclude p and number g. Their intersections with P(p) partition P(p) into disjoint sets of size b. All other queries distinct from p intersect P(p) in at most s objects. Every distinct pair intersects in at least lo objects, and all distinct triples have intersection size at most one.

**Definition 1.9 (One-positive recurrence).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.bound`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.bound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let d be the remaining depth and m the number of distinct distinguished queries already answered negatively. At d=0 or m≥g, the recurrence is zero. For d>0 and m<g, take the maximum of d−[m≠0]+bound(d−1,m+1) and min(s,g−m,d)+bound(d−1,m), with g and s fixed.

**Theorem 1.10 (Continuation after one positive response).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.one_positive`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.one_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume a grouped incidence profile. Let p be the positive query, N the negative queries and d the remaining depth, with p outside N and |N|+d=b. The continuation must be pathwise non-repeating starting with p and N already queried. Assume for every m<g that max(gb−mb−(b−m)s,(g−m)m) is at least two, using natural subtraction. The singleton leaf count on the surviving part of P(p) is at most bound(g,s,d,|N∩big(p)|).

Each unqueried distinguished group loses at most one object per negative nondistinguished query. A positive nondistinguished query therefore meets each surviving group in at most one object. The two-positive theorem bounds the positive child, while the negative child reduces depth and updates m. The terminal one-positive history has cardinality either zero or at least two, by the assumed floor.

**Definition 1.11 (First-positive branch bound).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.firstBound`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.firstBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For remaining depth d, take the maximum of bound(g,s,d,m) over natural m from zero to b−d, using natural subtraction.

**Definition 1.12 (Sum of first-positive bounds).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.totalBound`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.totalBound` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At depth zero the sum is zero. At depth d+1 add firstBound(g,s,b,d) to the sum at depth d.

**Theorem 1.13 (All-negative continuation).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.all_negative_spine`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.all_negative_spine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the grouped incidence profile and the one-positive floor hypothesis hold and every positive set lies in a common finite set U. Assume |U|>gb+b(gb−lo)+1. For an earlier all-negative query set N and a valid depth-d continuation, with |N|+d=b+1, the singleton leaf count among the remaining candidates is at most totalBound(g,s,b,d).

Once any query has been asked, the intersection lower bound limits every further negative cut outside its positive set. The terminal all-negative history therefore has more than one candidate. The first-positive bound applies at each positive child on the negative path, and induction sums these bounds.

**Definition 1.14 (Answer transcript).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.transcript`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.transcript` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Follow the query at each node using the object's membership response, recording that Boolean response before following the corresponding child.

**Definition 1.15 (Uniquely identified objects).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.identified`

*Formalization.* `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.identified` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The subset of a finite candidate set consisting of objects whose full transcript is shared by no distinct candidate.

**Theorem 1.16 (Singleton count equals identified cardinality).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.solved_eq_card_identified`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.solved_eq_card_identified` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite candidate set and depth-indexed tree, the singleton leaf count equals the cardinality of uniquely identified objects.

At each node the first Boolean distinguishes the two children. Each child contributes exactly its own identified objects, with disjoint contributions. At a leaf the transcript is constant, so identification occurs exactly for a singleton.

**Theorem 1.17 (Global identification bound).**

Lean statement: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.identified_le_totalBound`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.identified_le_totalBound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose the grouped incidence profile, one-positive floor and all-negative cardinality hypotheses of the preceding theorems hold. For any pathwise non-repeating tree of depth b+1 starting with U and the empty queried set, the number of uniquely identified objects is at most totalBound(g,s,b,b+1).

Start the all-negative continuation at the empty history and use the equality between singleton leaf count and uniquely identified cardinality. The bound holds for every query choice function of the preceding Boolean history.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.Profile`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.Tree`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.TripleSparse`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.all_negative_spine`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.bound`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.double_positive`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.firstBound`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.identified`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.identified_le_totalBound`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.one_positive`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.remaining`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.solved`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.solved_eq_card_identified`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.solved_le_card`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.totalBound`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.transcript`
- Truth anchor: `D5/S3/ConceptDynamics/Coding/DecisionTrees/GroupedQueryBound.valid`
