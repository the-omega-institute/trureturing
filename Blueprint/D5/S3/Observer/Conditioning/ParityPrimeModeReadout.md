# A real-coordinate test for the parity phase

## Abstract

Can the real part of a critical-line mode detect a successful six-bit parity fit?

At a positive real base b and a complex argument s, let W=b^s/√b. Its phase in turns is x, the fractional part of Im(s) log(b)/(2π). A trial chooses a circle-valued offset and six increments. Each binary word selects a sum of increments. The target is zero for even weight and x for odd weight. Write S(x,r) when some trial places at least 36 of the 64 words within r turns of their targets.

**Theorem 1.1 (Two closed bands in a single real coordinate).**

$$\forall b,s,r, H(b,s,r) \implies (S(x,r) \iff A(r,a))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/ParityPrimeModeReadout.prime_mode_parity_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The hypotheses H require b>0 and Re(s)=1/2. A negative radius admits no fit. Every phase fits when r≥1/20. For 0≤r<1/20, the test on a=Re(W) is cos(6πr)≤|a| or |a|≤sin(4πr), including equality at both thresholds. For a prime base and a nontrivial zeta zero, the frozen theorem riemannHypothesis in D5.S3.Zeros.GRH supplies Re(s)=1/2.

Taking the complex power at a positive base gives b^s=exp(s log b). On the critical line its magnitude is √b, so the normalizing division gives a=cos(Im(s) log b). Removing integer turns preserves the cosine. The absolute value also identifies phases a half turn apart and phases related by reflection.

Fold x to t between zero and one quarter by these two symmetries. The phase diagram permits a fit exactly when t≤3r or 1/4−t≤2r. On this arc cos(2πt) decreases from one to zero. In the intermediate range 0≤r<1/20, the two boundary values are cos(6πr) and cos(π/2−4πr)=sin(4πr). At radius zero the accepted absolute real coordinates are zero and one.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/ParityPrimeModeReadout.prime_mode_parity_criterion`
- Dependency: [D5/S3/Observer/Conditioning/ParitySmallNoisePhaseDiagram](ParitySmallNoisePhaseDiagram.md)
