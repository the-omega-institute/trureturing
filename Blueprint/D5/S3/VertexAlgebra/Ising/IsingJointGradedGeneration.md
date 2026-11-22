# Joint Graded Ising Generation

## Abstract

Finite joint generation by strictly negative modes of a graded Ising family.

Let Lₚ(n) be complex linear endomorphisms indexed by an axis p in I and an integer n, and let G(e) denote the grade of integer degree e. The shift law sends G(e) into G(e − n) under Lₚ(n). On a complex inner-product space, the adjoint law pairs Lₚ(n) with Lₚ(−n).

**Definition 1.1 (Ising weights).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.IsIsingWeight`

*Formalization.* `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.IsIsingWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An Ising weight is 0, 1/2, or 1/16.

**Theorem 1.2 (Weights from the cubic).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.of_cubic`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.of_cubic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If h(2h − 1)(16h − 1) = 0 for a complex h, then h is an Ising weight.

**Definition 1.3 (Joint highest weight).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.IsJointHighestWeight`

*Formalization.* `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.IsJointHighestWeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vector x is nonzero, Lₚ(0)x = h(p)·x for every p, and every positive mode of every axis kills x.

**Definition 1.4 (Span under strictly negative modes).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.negativeModeSpan`

*Formalization.* `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.negativeModeSpan` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the least complex submodule containing S and stable under Lₚ(n) for every p and n < 0.

**Theorem 1.5 (Contains the generators).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.subset_negativeModeSpan`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.subset_negativeModeSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every element of S belongs to its negative-mode span.

**Theorem 1.6 (Stable under negative modes).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.negativeModeSpan_closed`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.negativeModeSpan_closed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every p and n < 0, Lₚ(n) preserves the negative-mode span of S.

**Theorem 1.7 (Least stable submodule).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.negativeModeSpan_le`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.negativeModeSpan_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If U contains S and every strictly negative mode preserves U, the negative-mode span of S is contained in U.

**Theorem 1.8 (Degree bound).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.jointHighestWeight_degree_le`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.jointHighestWeight_degree_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the axis index set I is finite, the sum of zero modes acts as d on each G(d), and every axis satisfies the Ising cubic. A joint highest-weight vector in G(d) then satisfies 2d ≤ |I|.

For the next two results take a complex inner-product space and a finite axis index set. The zero modes commute pairwise and each preserves the common kernel of all positive modes. The shift and adjoint laws hold and every axis satisfies the Ising cubic.

**Theorem 1.9 (Descendants and highest weights).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.jointHighestWeight_grade_split`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.jointHighestWeight_grade_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If G(d) is finite dimensional, it is contained in the sum of the submodules Lₚ(−n)G(d − n) over p and n > 0 and the span of joint highest-weight vectors in G(d) whose axis weights are all Ising weights.

**Theorem 1.10 (Finite generation by negative modes).**

Lean statement: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.exists_finite_jointHighestWeight_negativeModeSpan`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.exists_finite_jointHighestWeight_negativeModeSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume all nonnegative grades are finite dimensional and algebraically span the carrier, negative grades vanish, and the sum of the zero modes acts as d on G(d). Along with the preceding shift, adjoint, zero-mode commutation, kernel preservation, and cubic hypotheses, this gives a finite set S whose negative-mode span is the entire carrier. Each generator lies in a grade d ≥ 0 with 2d ≤ |I| and has joint highest weight with an Ising weight at every axis.

## References

- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.IsIsingWeight`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.IsJointHighestWeight`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.exists_finite_jointHighestWeight_negativeModeSpan`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.jointHighestWeight_degree_le`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.jointHighestWeight_grade_split`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.negativeModeSpan`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.negativeModeSpan_closed`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.negativeModeSpan_le`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.of_cubic`
- Truth anchor: `D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration.subset_negativeModeSpan`
- Dependency: [D5/S3/VertexAlgebra/Ising/IsingGradedSplitting](IsingGradedSplitting.md)
