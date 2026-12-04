# A gap around the relevant contrast multiples

## Abstract

How much angular error leaves the optimal agreement on a two-level Boolean cube unchanged?

Fix a binary role table on the full n-bit cube with circle contrast z. A trial predicts a common offset plus one chosen increment for every active bit. Write A(t) for the number of residuals with circle norm at most the fixed nonnegative tolerance ε. For n≥2 put r=⌈n/2⌉. Under the separation hypothesis H(z), each multiple kz with 0<|k|≤r+1 must have norm strictly greater than 2(r+1)ε. For zero or one bit every binary role table has an exact ternary affine fit, so every contrast and nonnegative tolerance is allowed. Write I(c,e) for exact integer agreement, T(c,e) for the trial installing cz and increments eᵢz, and E(e) for ternary integer slopes.

**Theorem 1.1 (Ternary integer slopes dominate a noisy circle trial).**

$$\forall t, H(z) \implies (\exists c,e, E(e) \land A(t) \le I(c,e)) \land (\forall c,e, I(c,e) \le A(T(c,e)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/NoisyCubeIntegerAgreement.stable_agreement_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At or below half the cube a constant majority role suffices. Above half, every direction has an edge whose two endpoints both fit within ε. Subtract their two residuals. The direction increment is within 2ε of the contrast times the difference of the two target digits, an integer in {−1,0,1}.

Choose one fitted reference address y and let c be its target digit minus the sum of its integer slopes. First compare any two retained addresses at Hamming distance d≤r. The two endpoint residuals contribute at most 2ε. The bitwise errors cancel on common coordinates, and each differing coordinate costs at most 2ε. The residual integer k satisfies |k|≤d+1 and the norm of kz is at most 2(d+1)ε. The offset argument also allows a specified set of integer label differences. When every pair of words gives a difference in that set, only its nonzero members within the distance bound must clear the error budget. This forces k=0. A strict majority occupies more complete antipodal pairs than it leaves empty. Toggle a fixed block of ⌊n/2⌋ coordinates to send some complete pair into an occupied pair. A vertex in that translated pair lies within distance r of both original ends, and every other retained address lies within r of at least one end. Thus every retained address satisfies the same integer affine equality.

Installing an integer fit on the circle keeps every exact match inside the closed error window. The two inequalities therefore give equal best scores. The tolerable range uses a sufficient uniform reserve. In six bits a gap larger than 8ε through the fourth multiple suffices for the 729 slope vectors. In two bits equality can fail. With the XOR role, z=3/8, ε=1/16, origin −1/16 and increments 1/2, all four residuals have norm 1/16. An integer affine prediction satisfies the parallelogram identity and cannot match all four XOR values.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/NoisyCubeIntegerAgreement.stable_agreement_comparison`
- Dependency: [D5/S3/Observer/Conditioning/NonwrappingCubePhaseFits](NonwrappingCubePhaseFits.md)
