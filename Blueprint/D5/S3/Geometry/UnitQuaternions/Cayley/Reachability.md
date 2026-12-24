# Signed Quaternion Cayley Reachability

## Abstract

Exact round-distance budgets for signed quaternion Cayley steps.

**Definition 1.1 (Cayley coordinates).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Cayley/Reachability.chart`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/Cayley/Reachability.chart` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A pure quaternion with squared norm s has Cayley numerator with scalar coordinate 1 minus s and twice its imaginary coordinates. The common denominator is 1 plus s.

**Definition 1.2 (Signed unit Cayley step).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Cayley/Reachability.lift`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/Cayley/Reachability.lift` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Over the reals the Cayley lift has norm one. Its round angle from the identity is twice the arctangent of the norm of the pure input.

**Theorem 1.3 (Exact common-endpoint condition).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/Cayley/Reachability.reunion_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/Cayley/Reachability.reunion_iff` (`✓ std3`). ∎

*Citation.* Rida T. Farouki, Graziano Gentili, Hwan Pyo Moon, and Caterina Stoppato (2019). *Minkowski products of unit quaternion sets*. DOI: [10.1007/s10444-019-09687-9](https://doi.org/10.1007/s10444-019-09687-9). URL: <https://arxiv.org/abs/1901.07349>.

*Commentary.*

Two signed unit quaternions can reach a common endpoint using independently chosen lists of d left Cayley factors with input norms bounded by r if and only if their round distance is at most 4 d times arctan r, for positive d.

The triangle inequality bounds each endpoint displacement by the sum of its step angles. For the converse, choose an axis in the signed polar form of the relative quaternion and split its round angle equally among the two paths. The factors on the second path are the inverses of those on the first path.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Cayley/Reachability.chart`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Cayley/Reachability.lift`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/Cayley/Reachability.reunion_iff`
- Dependency: [D5/S3/Quantum/AURICOmega/UnitQuaternionPolar](../../../Quantum/AURICOmega/UnitQuaternionPolar.md)
