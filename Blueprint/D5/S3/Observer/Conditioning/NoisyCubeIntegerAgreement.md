# A gap around the relevant contrast multiples

## Abstract

How much angular error leaves the optimal agreement on a two-level Boolean cube unchanged?

Fix a binary role table on the full n-bit cube with circle contrast z. A trial predicts a common offset plus one chosen increment for every active bit. Write A(t) for the number of residuals with circle norm at most the fixed nonnegative tolerance ε. The separation hypothesis H(z) means that each multiple kz with 0<|k|≤n+1 has norm strictly greater than 2(n+1)ε. Write I(c,e) for exact integer agreement, T(c,e) for the trial installing cz and increments eᵢz, and E(e) for ternary integer slopes.

**Theorem 1.1 (Ternary integer slopes dominate a noisy circle trial).**

$$\forall t, H(z) \implies (\exists c,e, E(e) \land A(t) \le I(c,e)) \land (\forall c,e, I(c,e) \le A(T(c,e)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/NoisyCubeIntegerAgreement.stable_agreement_comparison` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At or below half the cube a constant majority role suffices. Above half, every direction has an edge whose two endpoints both fit within ε. Subtract their two residuals. The direction increment is within 2ε of the contrast times the difference of the two target digits, an integer in {−1,0,1}.

Choose one fitted reference address y and let c be its target digit minus the sum of its integer slopes. For any other retained address x subtract the reference equation. The two endpoint residuals contribute at most 2ε. The bitwise errors cancel on common coordinates, and each differing coordinate costs at most 2ε. Hence the residual integer k times z has norm at most 2(n+1)ε. Its absolute integer value is at most n+1. Strict separation forces k=0. Thus every retained address also satisfies the ordinary integer affine equality.

Installing an integer fit on the circle keeps every exact match inside the closed error window. The two inequalities therefore give equal best scores. The tolerable range uses a sufficient uniform reserve. In six bits a gap larger than 14ε makes the same 729 ternary slope vectors sufficient.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/NoisyCubeIntegerAgreement.stable_agreement_comparison`
- Dependency: [D5/S3/Observer/Conditioning/NonwrappingCubePhaseFits](NonwrappingCubePhaseFits.md)
