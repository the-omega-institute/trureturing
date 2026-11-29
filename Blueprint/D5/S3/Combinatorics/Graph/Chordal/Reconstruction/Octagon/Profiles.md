# Octagon gain profiles

## Abstract

Exact gain profiles give unit triangle curls at every height of the binary octagon construction.

**Definition 1.1 (Child headings).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.turn`

*Formalization.* `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.turn` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The false child turns by two octagon directions and the true child turns by seven.

**Definition 1.2 (Old edges across the children).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.oldCross`

*Formalization.* `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.oldCross` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At the common ancestor of two distinct leaves, the gain from the false side to the true side uses the next bit of each leaf. At height one the next bits are ignored.

In the ancestor's frame the spoke from a descendant leaf uses the first two bits below that ancestor. At height one only the first bit matters.

The outward link equals the heading normal times the projection coefficient, plus a tangent correction. The correction comes from the difference of the parent third-harmonic vector and the rotated child third-harmonic vector.

Write h for the square root of two minus one. Above height two the old-edge and spoke rows are affine in z, the power of minus h with exponent height minus three. For height at least four the preceding-height rows use z divided by minus h. The harmonic recurrence has fixed point minus h divided by the square root of two, so the link row is affine in z as well.

For height at least four, the parameter stays between minus h and h squared. These are the height-four and height-five parameters. Each signed facet inequality follows throughout the interval from its two endpoint inequalities. At heights one through three the rows are checked directly. All comparisons use rational coefficients of one and the square root of two. When the coefficients have opposite signs, comparison of their squared magnitudes decides the sign.

**Theorem 1.3 (Old-edge cap).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.oldCross_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.oldCross_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every positive height each old edge crossing the two children has norm at most one.

**Theorem 1.4 (Spoke bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.spoke_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.spoke_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At every positive height each spoke has norm at most two.

**Theorem 1.5 (Old leaves in different children).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_spoke_cross_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_spoke_cross_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The old edge from the false child to the true child plus the true spoke minus the false spoke has norm at most one.

**Theorem 1.6 (Old leaves separating one level lower).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_spoke_same_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_spoke_same_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At height at least two, the rotated child old edge plus the difference of the two parent spokes has norm at most one.

**Theorem 1.7 (Two old leaves on the false side).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_old_left_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_old_left_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At height at least two, add the rotated false-child edge to the crossing edge from the middle leaf, then subtract the crossing edge from the first leaf. The curl has norm at most one.

**Theorem 1.8 (Two old leaves on the true side).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_old_right_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_old_right_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At height at least two, add the rotated true-child edge to the crossing edge into the middle leaf, then subtract the crossing edge into the last leaf. The curl has norm at most one.

**Theorem 1.9 (A parent, a child and a common leaf).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_link_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_link_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At height at least two, the parent spoke minus the rotated child spoke plus the outward link has norm at most one.

**Theorem 1.10 (Contact on carrying edges).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.link_contact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.link_contact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed normal of the outgoing heading pairs with its link gain to give the projection coefficient. The tangent correction is orthogonal to this normal.

**Theorem 1.11 (Terminal link).**

Lean statement: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.spoke_one`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.spoke_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At height one the outward link is the negative of the corresponding old-to-fresh spoke.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.link_contact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.oldCross`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.oldCross_cap`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.spoke_cap`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.spoke_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_link_cap`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_old_left_cap`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_old_right_cap`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_spoke_cross_cap`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.triangle_spoke_same_cap`
- Truth anchor: `D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Profiles.turn`
- Dependency: [D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/Plane](Plane.md)
