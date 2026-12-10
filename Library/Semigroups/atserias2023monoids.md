---
bibkey: atserias2023monoids
authors: Albert Atserias and Phokion G. Kolaitis
year: 2023
title: "Consistency of Relations over Monoids"
doi: 10.48550/arXiv.2312.02023
url: https://arxiv.org/abs/2312.02023v1
claim: "Theorem 3 equates transportation, full-overlap gluing, running-intersection local-to-global consistency, and the three-edge path test for positive commutative monoids."
strata_touched:
  - D5/S3/ConceptDynamics/Gluing/WeightedRunningIntersection
  - D5/S3/ConceptDynamics/Gluing/WeightedGluingCharacterization
license: citation-only
triage: anchor
---

# Consistency of relations over monoids

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.2312.02023
- Exact version: https://arxiv.org/abs/2312.02023v1

Source anchors: Theorem 3 (Section 4.2) and the definitions of positive
commutative monoids and K-relations (Section 2).

Albert Atserias and Phokion G. Kolaitis, arXiv:2312.02023v1.
The cited version is the original version, rather than a later revision.

## Mathematical scope

Theorem 3 concerns finitely supported relations over a positive commutative
monoid, with finite attribute scopes and at least two monoid elements. Its
transportation property uses positive row and column dimensions. Positivity
means that a sum of two elements is zero only when both are zero. Its four clauses are the transportation property, gluing from equal
full overlap marginals, global consistency of pairwise jointly extendible
families on running-intersection hypergraphs, and the special case with
three edges AB, BC, CD on four distinct attributes.

The finite ordered construction extends a single prefix relation at each
step. A pairwise joint with an earlier edge supplies the separator equality;
composing marginals preserves all earlier relations in the same new joint.
The converse uses two disjoint tags for arbitrary row and column coordinates,
explicit pairwise joints, and positivity to remove forbidden fibers of one
common joint. Both matrix marginals come from that common joint.

The formal scope extends the source: the Lean transportation property
quantifies over all natural row and column dimensions, including zero.
The full four-way characterization uses Type-0 attributes and dependent
domains; the standalone overlap and running-intersection constructions are
universe-polymorphic. The Lean statements retain zero weights, empty supports,
empty attribute domains, empty scopes and empty families. They also include the trivial
monoid and arbitrary scopes: nontriviality and scope finiteness are not
needed by the proofs. The empty family uses zero on its empty union; a
nonempty family starts from its first table, retaining its total mass.
These are formalizations of known mathematics, with the stated wider
boundary cases, and carry no claim of mathematical novelty.
