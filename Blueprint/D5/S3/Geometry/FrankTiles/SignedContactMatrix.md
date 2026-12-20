# Spectral weights and the signed core

## Abstract

Folded spectral weights and equality of the signed and folded contact spectral radii.

**Theorem 1.1 (A nonnegative spectral subeigenvector).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.exists_radius_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedContactMatrix.exists_radius_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For any nonempty finite-index real matrix A with nonnegative entries, there is a vector v ≥ 0 with some positive coordinate and realRadius(A)·v_i ≤ sum_j A_ij v_j for every i. Take coordinatewise moduli of a complex eigenvector at maximum eigenvalue modulus and use the triangle inequality.

**Definition 1.2 (Lift a weight by absolute displacement).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedWeight`

*Formalization.* `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For a folded vector v, signedWeight assigns v_i at each displacement with absolute height i+1 in the core and zero elsewhere.

**Theorem 1.3 (Nonnegative lifted weights).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedWeight_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedWeight_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

A nonnegative folded vector gives nonnegative weights everywhere on the integers.

**Theorem 1.4 (Positive height evaluation).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedWeight_displacement`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedWeight_displacement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

At a folded state’s positive displacement the lifted weight equals that state’s vector coordinate.

**Theorem 1.5 (Positive support in the signed core).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedWeight_pos_mem_core`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedWeight_pos_mem_core` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Whenever the lifted weight is positive, the displacement belongs to contactCoreStates.

**Theorem 1.6 (A folded spectral weight on actual labels).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.exists_folded_radius_weight`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedContactMatrix.exists_folded_radius_weight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For k>0 some nonnegative folded weight v has a positive coordinate and its signed lift W obeys rho_k·W(s) ≤ the sum of W(3s+b-a) over the nine ordered digit pairs for every integer s. This lower row inequality suffices for the path law.

**Definition 1.7 (Signed state type).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.SignedCore`

*Formalization.* `D5/S3/Geometry/FrankTiles/SignedContactMatrix.SignedCore` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The signed-core state type is the subtype of integers in contactCoreStates.

**Definition 1.8 (Real folded matrix).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.foldedContactMatrix`

*Formalization.* `D5/S3/Geometry/FrankTiles/SignedContactMatrix.foldedContactMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The real folded matrix is the entrywise cast of the natural-valued forward contact count.

**Definition 1.9 (Real signed labelled matrix).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedContactMatrix`

*Formalization.* `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedContactMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The entry from signed core state s to signed core state t counts all ordered pairs (a,b) of digits with 3s+b-a=t.

**Definition 1.10 (Fold by absolute height).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.foldCore`

*Formalization.* `D5/S3/Geometry/FrankTiles/SignedContactMatrix.foldCore` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Each signed core state maps to its folded code, with height equal to its absolute integer displacement.

**Theorem 1.11 (Exact folded height).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.foldCore_height`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedContactMatrix.foldCore_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

The folded height of every signed core state equals its absolute displacement.

**Theorem 1.12 (Positive representative lies in the core).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.displacement_mem_core`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedContactMatrix.displacement_mem_core` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

Each folded code supplies its positive integer representative in contactCoreStates.

**Theorem 1.13 (Intertwining all powers under folding).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedContact_pow_mulVec_fold`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedContact_pow_mulVec_fold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every n and real folded vector v, the nth signed matrix power applied to v composed with foldCore equals the nth folded matrix power applied to v and then evaluated at the folded state. The one-step identity counts both signs and the power identity follows by induction.

**Theorem 1.14 (Equality of the two spectral radii).**

Lean statement: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedContactRadius_eq_contactRadius`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedContactRadius_eq_contactRadius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Natalie Priebe Frank, Jan Mazáč, May Mei, Petra Staynova and Kitty Yang (2026). *The Cantorval structure of digit tiles*. DOI: [10.48550/arXiv.2612.11349](https://doi.org/10.48550/arXiv.2612.11349). URL: <https://arxiv.org/abs/2612.11349v1>.

*Commentary.*

For every positive k, the signed core and folded contact matrices have the same spectral radius. The power intertwining at the all-ones vector gives equality of row-sum norms in the two nonnegative matrices and Gelfand’s formula identifies their radii.

## References

- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.SignedCore`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.displacement_mem_core`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.exists_folded_radius_weight`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.exists_radius_weight`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.foldCore`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.foldCore_height`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.foldedContactMatrix`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedContactMatrix`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedContactRadius_eq_contactRadius`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedContact_pow_mulVec_fold`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedWeight`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedWeight_displacement`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedWeight_nonneg`
- Truth anchor: `D5/S3/Geometry/FrankTiles/SignedContactMatrix.signedWeight_pos_mem_core`
- Dependency: [D5/S3/Geometry/FrankTiles/ContactRadius](ContactRadius.md)
- Dependency: [D5/S3/Geometry/FrankTiles/PrefixGeometry](PrefixGeometry.md)
