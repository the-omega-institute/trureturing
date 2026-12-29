# From permutation families to certified targets

## Abstract

Given a word-preserving bijection between ranks and permutations, the anchored certificate bounds admissible five-symbol families by eighteen.

**Definition 1.1 (Reading permutations as words).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.wordEmbedding`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.wordEmbedding` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read each permutation in position order. Equality of the resulting words gives equality at every position, so this map is injective and its finite-set image preserves cardinality.

**Theorem 1.2 (Admissibility in the word model).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.admissible_map_word`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.admissible_map_word` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a permutation family is admissible, its image under the word embedding is word-admissible. Each word rearranges the identity. The length-three subsequence condition carries over for distinct members, and a word's first three symbols witness the condition for a pair of equal members. For each ordered triple, a permutation omitting it supplies a word omitting it. Every word center rearranging the identity comes from a permutation, so the length-four exclusion transfers at every such center.

**Definition 1.3 (The ranks of a word family).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.anchoredRankFamily`

*Formalization.* `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.anchoredRankFamily` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given a finite word family G, select precisely the ranks whose stored words belong to G. This is the finite family submitted to the certificate.

**Theorem 1.4 (Recovering a valid word family from its ranks).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.map_anchoredRankFamily`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.map_anchoredRankFamily` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a bijection from ranks to permutations that agrees with the stored word at each rank. If every word in G rearranges the identity, select all ranks whose stored words belong to G. Mapping these ranks by the bijection and then reading the words recovers G. Every selected rank reads into G by construction, and every member of G comes from a permutation and hence from a rank. Injectivity preserves size.

**Theorem 1.5 (Coverage for a large anchored word family).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.anchored_word_coverage`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.anchored_word_coverage` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a bijection from ranks to permutations that agrees with the stored word at each rank. Let G be word-admissible, contain the identity, and have at least eighteen members. Its rank set has the same size, contains zero, and is a clique by the length-three subsequence test.

The ten cylinder codes come from the identity's triples. The decimal code is injective on triples, so a word omitting such a triple gives a rank outside its cylinder. Apply `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.anchored_coverage` with the kernel acceptance proof to obtain size eighteen for G and target membership for its rank set.

**Theorem 1.6 (An admissible permutation family reaches a target after relabelling).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.anchored_target_of_admissible`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.anchored_target_of_admissible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.WordBinding` and let F be an admissible permutation family of size at least eighteen. Embed F as words and use `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.exists_anchored_relabel` to send a member to the identity. Both steps preserve size and carry admissibility forward. Coverage gives size eighteen for F and shows that the ranks of the relabelled word family form a listed target.

**Theorem 1.7 (The upper bound given the rank correspondence).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.upper_bound`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.upper_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assuming WordBinding, every admissible permutation family has size at most eighteen. A family below eighteen already satisfies the bound. At or above eighteen, the anchored target theorem forces its size to equal eighteen.

## References

- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFive.exists_anchored_relabel`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.WordBinding`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate.anchored_coverage`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.admissible_map_word`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.anchoredRankFamily`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.anchored_target_of_admissible`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.anchored_word_coverage`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.map_anchoredRankFamily`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.upper_bound`
- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveClassification.wordEmbedding`
- Dependency: [D5/S0/Certificates/Combinatorics/UlamAnticodeFive](UlamAnticodeFive.md)
- Dependency: [D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate](UlamAnticodeFiveCertificate.md)
