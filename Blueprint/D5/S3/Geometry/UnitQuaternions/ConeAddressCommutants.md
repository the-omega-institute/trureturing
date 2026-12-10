# Address operators fixed by cone monodromy

## Abstract

Fixed operators on two antipodally matched copies of the tetrahedral corners.

A marked fiber has eight addresses. Each address consists of a copy index i and a corner x in the four-element group of bit pairs. A change of marking permutes the four corners in both copies in the same way. In the rational matrix algebra on these addresses, an operator is fixed precisely when it commutes with the corresponding permutation matrices. Equivalently, changing both corners in a matrix entry leaves its value unchanged.

**Theorem 1.1 (Transporting a cone constraint to every marking).**

$$\operatorname{FixedAtEveryMarking}\left(A\right) \Leftrightarrow \operatorname{FixedByTranslations}\left(A\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants.all_cones_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single cone acts by adding a bit to the first corner coordinate. Its nonidentity permutation exchanges two disjoint pairs. Conjugating by all corner permutations gives exactly the three nonidentity translations. Together with the identity they are the Klein four group. The proof checks both inclusions on the permutations and applies them to each matrix entry. The geometric assumption that a cone meridian acts by this double transposition comes from the spherical developing calculation.

**Theorem 1.2 (Independent entries of three fixed algebras).**

$$\operatorname{Coordinates}\left(C, 32\right) \land \left(\operatorname{Coordinates}\left(N, 16\right) \land \operatorname{Coordinates}\left(G, 8\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants.flat_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coordinates here means a rational linear equivalence given by reading representative entries in the actual matrices. Write C for the commutant of one cone, N for the commutant of all translations, and G for the commutant of the full permutation group. The row and column copy indices i,j are free in each case. For C, retain the two second corner bits and the difference of the first bits. The representative corners are (0,s) and (d,t). For N, retain only the corner difference d, represented by 0 and d. For G, retain whether the corners agree. Representatives start at (0,0) and end at (0,0) or (0,1).

In each case the orbit label survives every allowed change of marking, and every pair is reached from its representative. Consequently every assignment of rational values to those entries reconstructs a unique invariant matrix. There are four ordered choices of copy indices and respectively eight, four or two choices of orbit label. This gives 32, 16 or 8 free entries among the original 64. Multiplication is the inherited matrix product in each commutant.

**Theorem 1.3 (The global fixed algebra is a product of two matrix algebras).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants.full_commutant_alg_equiv`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants.full_commutant_alg_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The average on the four corner coordinates and its complementary projection are orthogonal idempotents. Their two side-multiplicity matrices determine the diagonal and off-diagonal entries of a fixed operator. The two projections have zero cross products, so this correspondence is an algebra equivalence.

**Theorem 1.4 (Two matrix blocks for one meridian).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants.cone_commutant_alg_equiv`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants.cone_commutant_alg_equiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The meridian exchanges the two values of one corner bit. The sum and difference of the common diagonal and off-diagonal blocks give four-dimensional sign blocks, and their half-sum and half-difference reconstruct the operator.

**Theorem 1.5 (The eight global orbit sums and their corner product).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants.global_orbit_sum_basis`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants.global_orbit_sum_basis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each side matrix unit take the equal-corner identity or the distinct-corner adjacency. Two changes of corner give three returns and two paths to every other corner.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants.all_cones_iff`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants.cone_commutant_alg_equiv`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants.flat_coordinates`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants.full_commutant_alg_equiv`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ConeAddressCommutants.global_orbit_sum_basis`
