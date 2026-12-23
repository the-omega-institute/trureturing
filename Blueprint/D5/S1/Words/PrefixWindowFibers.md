# Exact finite prefix observation fibers

## Abstract

The unread suffix is a free coordinate of a finite prefix observation.

**Theorem 1.1 (Every observed prefix leaves one free suffix).**

Lean statement: `D5/S1/Words/PrefixWindowFibers.fiber_card`

*Proof.* Machine-checked in Lean as `D5/S1/Words/PrefixWindowFibers.fiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Split the finite index into the observed prefix and the unread suffix. Fixing a prefix leaves exactly the function space on the unread indices. Its cardinality is the alphabet size to the unread length.

For an alphabet of sixty-four complete shell states, each unread shell contributes six unseen binary positions. For an alphabet of two raw bit states, each unread position contributes one.

## References

- Truth anchor: `D5/S1/Words/PrefixWindowFibers.fiber_card`
