# Counting four views from a squared complex phase

## Abstract

How many of the four quarter-turn views of a phase admit a six-bit parity fit?

A fit chooses one circle-valued offset and six increments. A word of even weight has target zero and a word of odd weight has target x turns. Count a view as successful when some fit matches at least 36 of the 64 targets with circular error at most r. Starting at t between zero and one quarter turn, test the four contrasts t+k/4 for k=0,1,2,3. Let N(t,r) count the successful views. Each view can choose its own fit.

**Theorem 1.1 (When the signal determines the indexed views).**

$$\forall p, H(p) \implies Q(Rp) = Q(p) \land N(p) = C(p,Q(p)) \land D(Q(p)) = d(p) \land (F(p) \iff N(p) \neq 2) \land (G(r) \iff (r \le 0 \lor 1/20 \le r))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/ParityQuarterOrbit.quarter_orbit_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write p=(t,r). The hypothesis H(p) means 0≤t≤1/4, and Rp shifts t by one quarter turn with r fixed. For any real r, set W=exp(2πit), put Q=|Im(W²)| and d=arcsin(Q)/(4π). The prediction C(p,Q(p)) is four when d≤2r or 1/4−d≤3r. Otherwise it is two when d≤3r and zero in the remaining cases. The second four-view condition includes the point d=1/8 at r=1/24. Each cutoff includes equality.

F(p) means that every representative with the same signal at this radius has the same decision at each of the four indices. G(r) means that one function of the signal and index gives the correct decision at every representative for that radius. In the formula D(a)=arcsin(a)/(4π). The distance d is the smaller of t and 1/4−t. Since 0≤4πd≤π/2 and Q=sin(4πd), the inverse sine recovers d. Two opposite views exchange the roles of these two distances when the phase shifts by one quarter turn. All representatives with the same signal have the same count. A count of zero or four fixes every decision. When the count is two, the reflected phase 1/4−t has the same signal and exchanges the successful pair with the other pair.

At r=1/48, the phases t=1/16 and t=3/16 both give Q=√2/2 and d=1/16, so each has two successful views. In the order k=0,1,2,3 their success patterns are respectively 1010 and 0101. Reflection exchanges the successful antipodal pairs. For 0<r<1/20 choose t=min(5r/2,1/8−r/2). Then 2r<t≤3r and 3r<1/4−t, so t and its reflection rule out any decoder valid for every phase. For r≤0 and for r≥1/20 both antipodal pairs always agree. One decoder declares a view successful exactly when the predicted count is four. Squaring W doubles its angle, so Q=|sin(4πt)|. Adding a quarter turn negates the sine and preserves its absolute value.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/ParityQuarterOrbit.quarter_orbit_count`
- Dependency: [D5/S3/Observer/Conditioning/ParitySmallNoisePhaseDiagram](ParitySmallNoisePhaseDiagram.md)
