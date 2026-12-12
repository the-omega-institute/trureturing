# Sharp Transient for Odd-Sign Cyclic Finite Chains

## Abstract

The attained worst first-periodic tick for prescribed finite chain sizes and periodic alphabet size.

**Theorem 1.1 (Sharp first-periodic tick).**

Lean statement: `D5/S1/FixedPoints/OddCyclicFiniteChainsSharpness.synchronous_sharpness`

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/OddCyclicFiniteChainsSharpness.synchronous_sharpness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let m be the smallest site size and L the maximum forward distance to a first size-m site. For every feasible periodic alphabet size r, put h equal to m minus r. The attained first periodic tick is kh plus L.

The witness places r recurrent labels in a central interval and orders the transient labels alternately below and above that interval. A site in the first L phases has room for the innermost temporary label u_h. Ordinary edges carry the symbols forward and the seam reverses the core and advances each surviving transient to the next temporary label. Extra ranks are capped on input.

The selected coordinate carries u_j in round j until the last temporary label merges into the adjacent recurrent endpoint. For L > 0 the merge occurs on the ordinary edge entering the first size-m site in round h. For L = 0 and h > 0 it occurs at the seam entering round h. For h = L = 0 the initial state is already periodic. Every visit to the first size-m site before the cutoff gives a distinct nonperiodic rank, and the r core ranks are periodic under two rounds. The acceptance theorem applied at this common alphabet size yields the exact global hitting time. The odd reorientation theorem allows any prescribed odd pattern by reflection on the same site sizes.

## References

- Truth anchor: `D5/S1/FixedPoints/OddCyclicFiniteChainsSharpness.synchronous_sharpness`
- Dependency: [D5/S1/FixedPoints/OddCyclicFiniteChains](OddCyclicFiniteChains.md)
