# Two marks on one right-phase circle

## Abstract

Can every Hopf ray probe together recover the six-bit quarter-turn count?

Choose a unit quaternion x. Mark it by right multiplication with cos(2πt)+i sin(2πt), and let R(x,t) record its two-term ray kernel against every unit quaternion probe. Write N(t,r) for the number of the four quarter-shifted contrasts at which some six-bit affine circle trial matches at least 36 parity targets within r turns. The fit may be chosen separately at each contrast.

**Theorem 1.1 (Indistinguishable ray profiles with different counts).**

$$\forall x,r, L(R,x,r)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/ParityHopfDescent.hopf_parity_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every unit quaternion x and real radius r, the law L says that the complete ray profile is constant along the right-phase fibre. A decoder from that profile to the quarter-orbit count, correct for every real mark on the fibre, exists exactly when r<0 or r≥1/20. The specific zero and eighth-turn marks have counts four and zero, respectively, exactly when 0≤r<1/24.

Right multiplication by a complex phase preserves the ray kernel against every probe. At a negative radius all four-view counts are zero. From radius 1/20 every contrast succeeds, so all counts are four. In each range a constant decoder works for every real mark.

Throughout 0≤r<1/20 the zero mark has four successful views. The one-tenth-turn mark has fewer than four because 2r<1/10 and 3r<3/20. Identical full ray profiles at these fixed marks therefore exclude a decoder. At r=1/24 the eighth-turn mark already has four successful views, and the one-tenth-turn mark still distinguishes the counts.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/ParityHopfDescent.hopf_parity_obstruction`
- Dependency: [D5/S3/Observer/Conditioning/ParityQuarterOrbit](ParityQuarterOrbit.md)
- Dependency: [D5/S3/Quantum/AURICOmega/QuaternionRayKernel](../../Quantum/AURICOmega/QuaternionRayKernel.md)
