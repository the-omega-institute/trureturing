# Counting four views from a squared complex phase

## Abstract

Which quarter-turn views of the same phase admit a six-bit parity fit?

A fit chooses one circle-valued offset and six increments. A word of even weight has target zero and a word of odd weight has target x turns. Count a view as successful when some fit matches at least 36 of the 64 targets with circular error at most r. Starting at t between zero and one quarter turn, test the four contrasts t+k/4 for k=0,1,2,3. Let N(t,r) count the successful views. Each view can choose its own fit.

**Theorem 1.1 (The common core and the two-view shell).**

$$\forall p, H(p) \implies Q(Rp) = Q(p) \land N(p) = C(p,Q(p)) \land D(Q(p)) = d(p)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/ParityQuarterOrbit.quarter_orbit_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0≤t≤1/4 and any real radius r, set W=exp(2πit), put Q=|Im(W²)| and d=arcsin(Q)/(4π). The count is four when d≤2r or 1/4−d≤3r. Otherwise it is two when d≤3r and zero in the remaining cases. The second four-view condition includes the point d=1/8 at r=1/24. Every comparison includes equality.

In the formula D(a)=arcsin(a)/(4π). The distance d is the smaller of t and 1/4−t. Since 0≤4πd≤π/2 and Q=sin(4πd), the inverse sine recovers d. Two opposite views exchange the roles of these two distances when the phase shifts by one quarter turn. Counting both pairs accounts for overlap at larger radii.

Squaring W doubles its angle, so Q=|sin(4πt)|. Adding a quarter turn negates the sine and preserves its absolute value.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/ParityQuarterOrbit.quarter_orbit_count`
- Dependency: [D5/S3/Observer/Conditioning/ParitySmallNoisePhaseDiagram](ParitySmallNoisePhaseDiagram.md)
