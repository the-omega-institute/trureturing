# An explicit cubic rotation of the actual Golay Leech lattice

## Abstract

An explicit cubic rotation of the actual Golay Leech lattice

**Definition 1.1 (The six ordered tetrads).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.tetrad`

*Formalization.* `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.tetrad` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The zero-based ordered tetrads are (0,1,2,3), (6,5,13,8), (7,10,11,18), (4,15,17,20), (14,16,22,19), and (9,12,21,23). Their internal order is part of the construction for the literal polynomial Golay encoder.

**Definition 1.2 (The signed four by four matrix).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.hadamard`

*Formalization.* `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.hadamard` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The rows are (-1,-1,-1,-1), (1,-1,-1,1), (1,1,-1,-1), and (1,-1,1,-1). It acts on column vectors.

**Definition 1.3 (The explicit ambient real linear map).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic`

*Formalization.* `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On each ordered tetrad the map is the displayed matrix divided by two. Its domain is the existing RealLeech.Space, with the original integer coordinates and no change of lattice realization.

**Theorem 1.4 (Preservation of the literal lattice).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_mem_lattice`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_mem_lattice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every member of RealLeech.lattice, its explicit cubic image belongs to that same lattice. The proof starts with IntegerLeech.representation and a message witnessing the quotient residue in the range of GolayEncoder.encode. Subtracting the odd generator 1-4e0 and the twelve doubled literal encoder columns leaves 4z. The original sum congruence, the odd generator sum twenty, and column sums sixteen imply that the coordinate sum of z is even. The residual is the sum of z_i times 4(e_i-e0), plus half the coordinate sum of z times 8e0. Kernel-checked parity, encoder and sum witnesses verify every generator image, including all twenty-three nonzero differences and the odd generator. The spanning argument treats arbitrary unbounded integer coordinates and does not enumerate the 4096 codewords.

**Theorem 1.5 (The cyclotomic relation on the full space).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_cyclotomic`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_cyclotomic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every real vector x satisfies x+cubic(x)+cubic(cubic(x))=0. The relation is verified from the explicit ordered tetrads and matrix, independently of lattice membership.

**Theorem 1.6 (Three applications give the identity).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_cube`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_cube` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ambient linear map has cube equal to the identity. Together with lattice preservation this supplies the inverse on the same actual lattice by applying the map twice. Charge-coordinate conjugation, a vertex algebra lift, and physical sewing are further constructions and are not asserted here.

## References

- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_cube`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_cyclotomic`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_mem_lattice`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.hadamard`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.tetrad`
- Dependency: [D5/S3/Arith/Lattices/Golay/RealLeech](RealLeech.md)
