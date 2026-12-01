# Two chords seen through an orthogonal projection

## Abstract

Orthogonal projection and the endpoint radii determine the direct and reflected chord lengths up to interchange.

**Theorem 1.1 (Recovering the unordered pair of chord lengths).**

$$x+y=2(s+t-2g)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/ProjectionRange/ReflectedChordGram.reflected_chord_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In any real inner-product space let P be the orthogonal projection onto the orthogonal complement of the span of a vector n, and let R be reflection in that same subspace. The zero normal gives the identity maps. For any u,v write p=Pu, q=Pv, s=‖u‖², t=‖v‖², g=⟪p,q⟫ and G=‖p‖²‖q‖²−g². Write x=‖u−v‖² and y=‖u−Rv‖². Their sum is x+y=2(s+t−2g), and their product C=xy equals (s−t)²+4(t‖p‖²+s‖q‖²−(s+t)g−G).

These two observed coefficients determine the unordered squared chord lengths: a pair a,b has the displayed sum and product exactly when it is x,y in either order. Indeed, x and y are the roots, with multiplicity, of the monic quadratic with these coefficients. The nonnegative square roots give the unordered chord lengths. The labeling can be ambiguous. In the Euclidean plane with n=(0,1) and u=(1,1), the choices v=(0,1) and v=(0,−1) have identical projections and radii but interchange the squared lengths 1 and 5.

When u and v have a common norm r, put d=‖p−q‖. Then C=4(r²d²−G). The Cauchy–Schwarz inequality gives G≥0, so ‖u−v‖‖u−Rv‖≤2rd, with equality exactly when G=0. The projected points coincide exactly when u=v or u=Rv. For any N perpendicular to v and any K perpendicular to Rv, the product |⟪N,u⟫| |⟪K,u⟫| is at most 2rd‖N‖‖K‖. In particular, taking K=RN and a unit N perpendicular to v gives 2rd≥|⟪N,u⟫| |⟪RN,u⟫|.

For n≠0 normalize the normal to length one. The visible inner product is the ambient inner product minus the product of the two signed normal components. Reflecting v changes only the sign of its normal component. Multiplying the two squared chord lengths cancels the sign and leaves the displayed Gram determinant. For the component estimate, apply Cauchy–Schwarz to u−v against N and to u−Rv against K.

## References

- Truth anchor: `D5/S3/Geometry/ProjectionRange/ReflectedChordGram.reflected_chord_product`
