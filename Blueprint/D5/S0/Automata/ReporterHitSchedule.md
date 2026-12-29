# Covering clock phases with one repeated pattern

## Abstract

The orbit of a block length determines the shortest input covering all but one phase.

Word denotes finite binary words. The pattern needle(a,b,n) is a followed by n copies of b. The letters are distinct. Prefix(u,x) means x starts with u, and replicate(n,b) is the word of n copies of b. A hit at position j means that j is positive, at most length(x), and the first j bits end in the pattern. Covers(q,w,x) requires a hit of w in x at one of the two residues in each pair of different residues modulo q. Equivalently, at most one residue is missed.

All arithmetic uses natural numbers. Write d for n plus one, g for gcd(d,q), and r for orbit(q,d), which equals q divided by g. The function div is integer division rounded down. The prefix requirement models the bits needed to detect a match crossing the boundary of an unknown past.

**Theorem 1.1 (Exact budget for covering the phases).**

$$\forall q \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall a \in Bool,\; \forall b \in Bool,\; 2 \le q \Rightarrow \left(0 < n \Rightarrow \left(a \ne b \Rightarrow \left(\forall N \in \mathbb{N},\; ((\exists x \in Word,\; (Prefix\left(replicate\left(n, b\right), x\right) \land (length\left(x\right) \le N \land Covers\left(q, needle\left(a, b, n\right), x\right)))) \Leftrightarrow q \cdot (n + 1) - 1 + div\left(q - 2, orbit\left(q, n + 1\right)\right) \le N)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Automata/ReporterHitSchedule.needle_cover_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose q minus one hits in distinct classes and sort their endpoints. The first endpoint is at least 2d − 1 because a cannot occur in the required prefix. A later copy cannot start inside an earlier one, so every gap is at least d. Each group of r consecutive gaps sums to at least rd + 1, since rd is divisible by q and the endpoints have different residues. Grouping the q − 2 gaps gives the asserted lower bound. For equality, start with the prefix and append q − 1 copies of the pattern, inserting one extra bit before each copy whose zero-based index is a positive multiple of r. Endpoint i is 2d − 1 + id + div(i,r). Equal residues would give equal quotients div(i,r) modulo g, hence equal quotients since both are below g. Cancelling d modulo q then forces the indices to agree modulo r. They lie in the same block of r indices and must coincide. The last endpoint gives the claimed length.

## References

- Truth anchor: `D5/S0/Automata/ReporterHitSchedule.needle_cover_iff`
- Dependency: [D5/S0/Automata/PeriodicReport](PeriodicReport.md)
