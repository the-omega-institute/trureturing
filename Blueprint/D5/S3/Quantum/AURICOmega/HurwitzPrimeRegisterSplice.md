# Multiplicative addresses of signed Hurwitz splices

## Abstract

Classify signed Hurwitz gate splices whose six-prime addresses multiply exactly.

**Theorem 1.1 (Nine exact pairings).**

Lean statement: `D5/S3/Quantum/AURICOmega/HurwitzPrimeRegisterSplice.register_splice_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HurwitzPrimeRegisterSplice.register_splice_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take one of the 64 bilateral gates, with rotors from (1±i±j±k)/2. For each of the three sign positions, a positive sign selects the corresponding prime. The inner trigram uses 2, 3 and 5, and the outer trigram uses 7, 11 and 13. Multiply the selected primes to obtain its address.

A first and second gate have the same signed action as a target on every rational quaternion, with the first two addresses multiplying to the target address, exactly when each spin factor independently has index triple (3,6,2), (5,3,1) or (6,5,4). The three indices are in chronological order followed by the target. The two independent choices yield nine ordered triples of gates.

Coprimality between the two prime alphabets splits exact multiplication into two three-prime equations. With that constraint, the signed multiplication table of the eight rotors gives exactly the three positive matches and excludes all negative matches. The existing all-input relation then recombines the two rotors.

For example, indices 27, 54 and 18 have addresses 14, 65 and 910. The indirect route sends i to −j and then k. The direct route sends i to k. In the book’s application, the assigned reading T(N)=c log N with one fixed c adds across this splice. At a common unit angular speed the elapsed times along the short great-circle arcs are π for the two legs and π/2 for the direct leg.

The book example and its quaternion calculation appear in https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7411693891 . The register classification and exact Lean replay are recorded in https://github.com/the-omega-institute/trureturing-requests/issues/1418#issuecomment-7412041759 .

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HurwitzPrimeRegisterSplice.register_splice_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/HurwitzGateRelation](HurwitzGateRelation.md)
