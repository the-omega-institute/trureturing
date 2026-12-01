# Two chords seen through an orthogonal projection

## Abstract

Orthogonal projection determines the product of the lengths of the direct and reflected chords when the endpoint radii are known.

**Theorem 1.1 (Chord product, equality, and the two lifts of an observed point).**

$$C=4(r^{2}d^{2}-G)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProjectionRange/ReflectedChordGram.reflected_chord_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In any real inner-product space let P be the orthogonal projection onto the orthogonal complement of the span of a vector n, and let R be reflection in that same subspace. The zero normal gives the identity maps. For any u,v write p=Pu, q=Pv, s=‖u‖², t=‖v‖², g=⟪p,q⟫ and G=‖p‖²‖q‖²−g². The squared chord product C=‖u−v‖²‖u−Rv‖² equals (s−t)²+4(t‖p‖²+s‖q‖²−(s+t)g−G).

When u and v have a common norm r, put d=‖p−q‖. Then C=4(r²d²−G). The Cauchy–Schwarz inequality gives G≥0, so ‖u−v‖‖u−Rv‖≤2rd, with equality exactly when G=0. The projected points coincide exactly when u=v or u=Rv. For any N perpendicular to v and any K perpendicular to Rv, the product |⟪N,u⟫| |⟪K,u⟫| is at most 2rd‖N‖‖K‖. In particular, taking K=RN and a unit N perpendicular to v gives 2rd≥|⟪N,u⟫| |⟪RN,u⟫|.

For n≠0 normalize the normal to length one. The visible inner product is the ambient inner product minus the product of the two signed normal components. Reflecting v changes only the sign of its normal component. Multiplying the two squared chord lengths cancels the sign and leaves the displayed Gram determinant. For the component estimate, apply Cauchy–Schwarz to u−v against N and to u−Rv against K.

## References

- Truth anchor: `D5/S3/Geometry/ProjectionRange/ReflectedChordGram.reflected_chord_product`
