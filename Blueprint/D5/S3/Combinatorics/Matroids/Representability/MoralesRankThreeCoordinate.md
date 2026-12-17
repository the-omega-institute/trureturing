# Projective coordinates forcing characteristic 103

## Abstract

A normalized frame, fifteen intersection constraints and a nonzero column 18 determine the nineteen columns up to nonzero scale. The additional dependence of columns 13, 15 and 18 forces characteristic 103.

**Definition 1.1 (The nineteen integer points).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.integerPoint`

*Formalization.* `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.integerPoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The points are indexed from 0 through 18. Their coordinates are (1,0,0), (0,1,0), (0,0,1), (1,1,1), (0,1,1), (1,1,0), (1,2,1), (2,2,1), (2,3,2), (1,2,2), (0,1,2), (1,0,−1), (1,0,−3), (1,4,2), (13,22,16), (5,8,5), (10,13,5), (52,39,15), (52,15,15).

**Definition 1.2 (Four-point projective frame).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.HasNormalizedFrame`

*Formalization.* `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.HasNormalizedFrame` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each of the first four columns is a nonzero scalar multiple of its prescribed integer point cast into the field.

**Definition 1.3 (Incidence constraints).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.HasIntersections`

*Formalization.* `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.HasIntersections` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At each step the determinants of the target column with each of the two prescribed earlier pairs vanish. The determinant formed by either pair and the first column of the other pair is nonzero. These conditions allow column 18 to be zero. Interpreting that column as a projective point requires the separate hypothesis that it is nonzero.

**Theorem 1.4 (Incidences determine projective coordinates).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.forced_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.forced_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over any field K, for a nineteen-column family in K³ satisfying the frame and all fifteen intersection conditions, with column 18 nonzero, every column is a nonzero scalar multiple of its prescribed point. Each earlier column occurs in one of the nonzero determinant premises, so it is nonzero. Strong induction uses the cross product of the two line normals. The nonzero common point forces the resulting scalar to be nonzero even in positive characteristic.

**Theorem 1.5 (The exceptional determinant).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.exceptional_integer_det`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.exceptional_integer_det` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The determinant with ordered integer columns 13, 15, 18 is exactly 103.

**Theorem 1.6 (The exceptional dependence forces 103 to vanish).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.cast_103_eq_zero_of_normalized`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.cast_103_eq_zero_of_normalized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every field K, the normalized frame, the intersection conditions, nonzero column 18 and dependence of columns 13, 15, 18 imply that the image of 103 in K is zero. Nonzero scalar factors cancel.

**Definition 1.7 (The reference column matroid).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.candidate`

*Formalization.* `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.candidate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.columnMatroid` to the nineteen prescribed integer points reduced in ZMod 103.

**Theorem 1.8 (Arbitrary representations give normalized coordinates).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.exists_normalized_representation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.exists_normalized_representation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every field K and every K-module on an additive commutative group, suppose the vector family represents the reference matroid in the sense of `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.Represents`. Restrict to the span of the first three columns and use their basis coordinates. The fourth point has three nonzero coordinates, so an invertible diagonal map normalizes it. The resulting family in K³ has the normalized frame, every column is nonzero, and for every ordered triple its determinant is nonzero exactly when the reference determinant is nonzero.

**Theorem 1.9 (Every representation annihilates 103).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.cast_103_eq_zero_of_represents`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.cast_103_eq_zero_of_represents` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every representation of the reference column matroid, over any field and in any vector space, forces 103 to be zero in that field. The normalized family inherits the fifteen incidences and the exceptional dependence.

**Theorem 1.10 (Characteristic of every representing field).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.ringChar_eq_103_of_represents`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.ringChar_eq_103_of_represents` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Since 103 is prime, every representation of the reference matroid over any field K in any K-module forces ringChar K = 103.

**Theorem 1.11 (Transfer by agreement on all independent subsets).**

Lean statement: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.ringChar_eq_103_of_same_independence`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.ringChar_eq_103_of_same_independence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any field K, any K-module on an additive commutative group and any nineteen-column family v, if for every subset I of Fin 19 the reference columns are linearly independent on I exactly when v is linearly independent on I, then ringChar K = 103.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.HasIntersections`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.HasNormalizedFrame`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.candidate`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.cast_103_eq_zero_of_normalized`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.cast_103_eq_zero_of_represents`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.exceptional_integer_det`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.exists_normalized_representation`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.forced_coordinates`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.integerPoint`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.ringChar_eq_103_of_represents`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate.ringChar_eq_103_of_same_independence`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.Represents`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.columnMatroid`
- Dependency: [D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge](../Spikes/MoralesMatroidBridge.md)
