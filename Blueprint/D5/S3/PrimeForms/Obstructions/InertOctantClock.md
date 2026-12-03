# Inert-prime exponents of rational octant clocks

## Abstract

The clock denominator exponent equals twice the pivot denominator exponent at an inert prime on a locally primitive rational sphere.

**Theorem 1.1 (The clock denominator doubles the pivot denominator exponent).**

$$\forall a \in \mathbb{N}, b \in \mathbb{N}, i \in \mathbb{N}, j \in \mathbb{N}, k \in \mathbb{N}, d \in \mathbb{N}, p \in \mathbb{N},\; (\left(\neg (p \mid a)\right) \land \left(\left(\neg (p \mid i \land \left(p \mid j \land p \mid k\right))\right) \land \left(\operatorname{Nat}.\operatorname{Prime}\left(p\right) \land \left(p \bmod 4 = 3 \land \left(p \mid b \land \left(i^{2} + j^{2} + k^{2} = d^{2} \land a^{2} \cdot d^{2} + 2 \cdot i \cdot j \cdot a \cdot b = k^{2} \cdot b^{2}\right)\right)\right)\right)\right)) \Rightarrow (p \mid d \land \left(\left(\neg (p \mid i)\right) \land \left(\left(\neg (p \mid j)\right) \land \left(\left(\neg (p \mid k)\right) \land padicValNat\left(p, b\right) = 2 \cdot padicValNat\left(p, d\right)\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/PrimeForms/Obstructions/InertOctantClock.clock_denominator_exponent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write vₚ(n) for padicValNat p n on positive integers. The assumptions require p not to divide a and at least one of i,j,k to be nonzero modulo p. They permit scaling the fraction and the pivot by factors prime to p.

By hypothesis a is nonzero modulo p. Reducing the cleared clock equation modulo p gives a²d² = 0, so p divides d. The sphere equation then gives i²+j²+k² = 0 modulo p. If one numerator vanishes modulo p, the other two satisfy u²+v² = 0. If one is nonzero, name it v so that (u/v)² = −1 in the field of residues modulo p. Since p ≡ 3 mod 4, −1 is a nonsquare, so both remaining numerators vanish. This would make all three numerators zero modulo p, contrary to local primitivity. All three numerators are therefore units modulo p.

The local hypotheses give a > 0 and exclude d = 0 by the sphere equation. The clock then excludes b = 0. Rearrange the cleared clock as a²d² = b(bk²−2aij). The second factor is positive because a, b and d are positive. Modulo p it equals −2aij, which is nonzero because p is odd and a, i and j are units. The second factor and a each have valuation zero. Taking valuations on both sides gives vₚ(b) = 2vₚ(d).

For a reduced clock a/b with p dividing b, coprimality implies p does not divide a. The cleared clock then gives p dividing d. If d is the least denominator, primitivity prevents p from dividing i, j and k together. The local theorem applies.

For the octant path from (1,0,0) to (0,1,0) through (x,y,z), the angular length ℓ is arccos(x) + arccos(y). The cosine addition formula and x²+y²+z² = 1 give H = −cos(ℓ) = √(x²y²+z²)−xy, hence H²+2xyH = z². For positive rational H = a/b and (x,y,z) = (i,j,k)/d, multiplying by b²d² gives the displayed clock equation. Since p divides b and a is a unit modulo p, the rational valuation satisfies −vₚ(H) = vₚ(b) = 2vₚ(d). Each pivot coordinate has valuation −vₚ(d) because its numerator is a unit.

The pivots (2,2,1)/3 and (22,142,31)/147 both have H = 1/9. For p = 3, their least denominators have exponent one and all their numerators are units modulo three, in agreement with v₃(9) = 2. At H = 1/3, the denominator exponent is one, so a rational pivot would require 1 = 2v₃(d), which is impossible. Thus H = 1/3 excludes every rational octant pivot.

## References

- Truth anchor: `D5/S3/PrimeForms/Obstructions/InertOctantClock.clock_denominator_exponent`
- Dependency: [D5/S3/PrimeForms/ThreeModFourDescent](../ThreeModFourDescent.md)
