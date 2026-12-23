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

**Theorem 1.7 (Isometry of the actual block rotation).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_pairing`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_pairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all real coordinate vectors x and y, pairing(cubic(x),cubic(y)) equals pairing(x,y), where pairing is the original dot product divided by eight. The location map is inverse to the six ordered tetrads, so the global sum is the sum of six four-coordinate sums. Expanding the displayed matrix in each tetrad proves the dot-product identity.

**Theorem 1.8 (The defect scales the pairing by three).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.defect_pairing`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.defect_pairing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put D(x)=x-cubic(x). For every x and y in the full real space, pairing(D(x),D(y))=3 pairing(x,y). Isometry applied to x and cubic(y), followed by cubic squared(y)=-y-cubic(y), gives pairing(cubic(x),y)+pairing(x,cubic(y))=-pairing(x,y). Bilinear expansion of pairing(D(x),D(y)) then yields the factor three.

**Definition 1.9 (The signed short vectors).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.shortVector`

*Formalization.* `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.shortVector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The integer vector shortVector(i,j,a,b) is 4a at coordinate i plus 4b at coordinate j. The short-probe theorem takes distinct i and j and each of a and b equal to either one or minus one.

**Theorem 1.10 (Actual short probes and their defect images).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.short_probe`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.short_probe` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every distinct pair of coordinates and all four sign choices, the signed vector belongs to the actual Golay lattice and has squared norm four in the dot-over-eight pairing. Its parity witness is zero, its quotient residue word is zero, and its coordinate sum is eight, zero or minus eight. Its two nonzero squared coordinates sum to thirty-two. The defect image belongs to the same lattice by additive closure and cubic lattice preservation, and the defect pairing identity gives squared norm twelve.

**Theorem 1.11 (Disjoint supports give orthogonal defect images).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.defect_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.defect_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If at every coordinate at least one of x and y vanishes, their coordinatewise products vanish, hence pairing(x,y)=0. The factor-three identity proves pairing(D(x),D(y))=0. This applies in particular to signed short vectors on disjoint pairs of coordinates, including the preimages used by the supported probe family.

**Theorem 1.12 (Sharp minimum of the actual defect lattice).**

Lean statement: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.defect_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.defect_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonzero vector x of the actual Leech lattice has pairing(D(x),D(x)) at least twelve. The original IntegerLeech.minimum_norm bounds the squared norm of x below by four, and the factor-three identity supplies the lower bound. The signed vector 4(e0+e1) attains twelve after applying D. The identity also implies that a nonzero x has a nonzero defect image, since its defect squared norm is positive.

## References

- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_cube`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_cyclotomic`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_mem_lattice`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.cubic_pairing`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.defect_minimum`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.defect_orthogonal`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.defect_pairing`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.hadamard`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.shortVector`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.short_probe`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/LeechCubicRotation.tetrad`
- Dependency: [D5/S3/Arith/Lattices/Golay/RealLeech](RealLeech.md)
