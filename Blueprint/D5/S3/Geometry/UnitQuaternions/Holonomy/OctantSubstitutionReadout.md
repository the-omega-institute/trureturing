# One unmarked substitution in octant transport

## Abstract

Either terminal alphabet needs seven adaptive observations when at most one reported symbol is wrong.

**Theorem 1.1 (Seven adaptive readings are necessary and sufficient).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantSubstitutionReadout.substitution_optimum`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantSubstitutionReadout.substitution_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The hidden state is one of the twenty-four proper cube rotations. Each new run uses the same hidden state and a chosen reference in the calibrated frame. Its exact symbol is a trace or a full conjugacy class. Across all runs an adversary may replace at most one symbol by any other legal symbol and gives no warning.

For either alphabet there is a strategy that leaves at most one compatible state in seven readings. The adversary can preserve ambiguity through six readings for every choice of references. The update keeps the candidates with zero and with one mismatch. The proof checks an explicit trace strategy and an adversary for full classes. A change of group coordinates reduces every first reference to the identity. Mapping a class symbol to its trace transfers the two bounds to both alphabets.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Holonomy/OctantSubstitutionReadout.substitution_optimum`
- Dependency: [D5/S3/Geometry/UnitQuaternions/Holonomy/OctantAdaptiveReadout](OctantAdaptiveReadout.md)
