# Fixed-Iterate Counts for Cyclic Finite Chains

## Abstract

Exact counts of labeled periodic configurations fixed by each synchronous iterate.

**Theorem 1.1 (Ordinary rotation).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChainOrbitCounts.even_fixed_iterate_count`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/CyclicFiniteChainOrbitCounts.even_fixed_iterate_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The periodic word conjugacy gives an ordinary rotation of the equilibrium labels. A word fixed after t ticks extends to a stream with periods k and t, so it is determined by one freely chosen letter for each residue modulo gcd(k,t). The count is r to that power, where r is the number of equilibrium labels. At tick zero this counts the entire valid periodic restriction.

**Theorem 1.2 (Rotation with a reversing seam).**

Lean statement: `D5/S1/FixedPoints/CyclicFiniteChainOrbitCounts.odd_fixed_iterate_count`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/CyclicFiniteChainOrbitCounts.odd_fixed_iterate_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cut the periodic word immediately after the seam. Its stream extension reverses each label upon translation by k and therefore repeats after 2k. Return after t ticks means repetition modulo d = gcd(2k,t). When d divides k, every residue must carry the unique middle label, which exists exactly for odd r. Otherwise translation by k pairs residues separated by d/2, and one letter from the r periodic labels can be chosen freely per pair.

Equivalently, with g = gcd(k,t), an even quotient t/g gives r to the power g. An odd quotient gives one configuration for odd r and zero for even r. At tick zero the count is the whole periodic restriction. With one site, the odd ticks fix only the middle label and the even ticks fix every periodic label.

## References

- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChainOrbitCounts.even_fixed_iterate_count`
- Truth anchor: `D5/S1/FixedPoints/CyclicFiniteChainOrbitCounts.odd_fixed_iterate_count`
- Dependency: [D5/S1/FixedPoints/CyclicFiniteChains](CyclicFiniteChains.md)
- Dependency: [D5/S1/FixedPoints/OddCyclicFiniteChains](OddCyclicFiniteChains.md)
