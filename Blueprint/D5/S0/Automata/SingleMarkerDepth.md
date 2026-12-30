# Constant and needle patterns with one marked phase

## Abstract

With one marked phase, feedback and preset inputs have equal optimal costs for constant and needle patterns.

A binary pattern w and a table A with entries in Y are known. Single(q,p,A,blank) means that A has period q and A(i) differs from blank exactly when i and p are congruent modulo q. After an unknown finite binary history u, input bit j reveals A(length(u) + j) if the word so far ends in w, and blank otherwise. New bits are numbered from one. The empty pattern always matches.

The target is the initial residual, the function taking every continuation to its output list. A successful experiment separates any two histories with different residuals. An adaptive experiment chooses each bit or stops according to earlier observations. A preset experiment fixes one word before any observation. Cost counts input bits. A worst-case bound applies to every actual history. All numbers are natural and subtraction stops at zero.

AdaptiveCost and FixedCost mean that such an experiment exists within budget N. Write replicate(d,b) for d copies of b, and needle(a,b,n) for a followed by n copies of b. The orbit(q,d) of a step of size d is q divided by gcd(d,q). The function div rounds the quotient down.

Follow the input choices made after blank observations, stopping at the budget or the end of the path. Complete matches in this word must end in at least q minus one residue classes. If two classes are missed, choose two history lengths placing the marked times in those classes. For a nonempty pattern, fill the histories with the opposite of its first bit to prevent crossing matches. For the empty pattern every positive position is a hit. Both actual runs then produce only blanks. The cost bound prevents any further query at the cutoff. A continuation of length at least max(1,length(w)) ending in w at one missed residue marks just one of these histories. This reasoning does not require an entire hypothetical blank path to be realizable.

Conversely, complete matches covering all but one residue distinguish different phases. With the same phase, a difference due to a crossing match can be seen by starting with the nonempty proper suffix of w ending at that match. In both families one initial run of identical bits covers all these suffixes. An adaptive tree can always play a preset word.

**Theorem 1.1 (A constant pattern, including the empty word).**

$$\forall Y \in \operatorname{Type},\; \forall q \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall A \in (\mathbb{N} \to Y),\; \forall blank \in Y,\; Single\left(q, p, A, blank\right) \Rightarrow \left(2 \le q \Rightarrow \left(\forall d \in \mathbb{N},\; \forall b \in Bool,\; \forall N \in \mathbb{N},\; ((AdaptiveCost\left(replicate\left(d, b\right), A, blank, N\right) \Leftrightarrow max\left(1, d\right) + q - 2 \le N) \land (FixedCost\left(replicate\left(d, b\right), A, blank, N\right) \Leftrightarrow max\left(1, d\right) + q - 2 \le N))\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/SingleMarkerDepth.constant_depth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first possible complete hit is at the larger of one and d. The required distinct residues need at least q minus one separate hits. Repeating b through the resulting bound gives consecutive hits and starts with the tail.

**Theorem 1.2 (A different leading bit).**

$$\forall Y \in \operatorname{Type},\; \forall q \in \mathbb{N},\; \forall p \in \mathbb{N},\; \forall A \in (\mathbb{N} \to Y),\; \forall blank \in Y,\; Single\left(q, p, A, blank\right) \Rightarrow \left(2 \le q \Rightarrow \left(\forall a \in Bool,\; \forall b \in Bool,\; a \ne b \Rightarrow \left(\forall n \in \mathbb{N},\; 0 < n \Rightarrow \left(\forall N \in \mathbb{N},\; ((AdaptiveCost\left(needle\left(a, b, n\right), A, blank, N\right) \Leftrightarrow q \cdot (n + 1) - 1 + div\left(q - 2, orbit\left(q, n + 1\right)\right) \le N) \land (FixedCost\left(needle\left(a, b, n\right), A, blank, N\right) \Leftrightarrow q \cdot (n + 1) - 1 + div\left(q - 2, orbit\left(q, n + 1\right)\right) \le N))\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/SingleMarkerDepth.needle_depth` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compare two equal-length histories, one consisting of b bits ending in a single a and the other entirely of b bits. Choose their common length so that the nth new bit is marked. Starting with n copies of b separates them. If the truncated blank path misses this prefix, both histories see blanks through the available first n queries. Every later test depends only on the continuation and their common phase, so the adaptive tree cannot distinguish them. This forces the prefix on the very path used for phase coverage. The exact phase coverage theorem now supplies both the bound and a preset word attaining it.

## References

- Truth anchor: `D5/S0/Automata/SingleMarkerDepth.constant_depth`
- Truth anchor: `D5/S0/Automata/SingleMarkerDepth.needle_depth`
- Dependency: [D5/S0/Automata/ReporterHitSchedule](ReporterHitSchedule.md)
- Dependency: [D5/S0/Automata/ReporterIdentification](ReporterIdentification.md)
