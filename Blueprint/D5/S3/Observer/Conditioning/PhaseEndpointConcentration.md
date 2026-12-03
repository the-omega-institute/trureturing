# Measuring concentration near the reconstructed endpoints

## Abstract

How close must the phase law be to the endpoints of its reconstructed chord?

Fix h>0 and h²+y²=1, so that (−h,y) and (h,y) are the endpoints of a horizontal chord. For a unit phase (u,v), its squared distance to the nearer endpoint is L²(u,v)=(|u|−h)²+(v−y)². Let P(C) mean that L²(u,v)≤C(v−y)² on the entire unit circle.

For any finite array with weights wᵢ≥0, write W[f]=∑wᵢfᵢ. Every positive-weight (Xᵢ,Yᵢ) has unit norm. A real Sᵢ satisfies Xᵢ=Sᵢ|Xᵢ| there, fixing it to the sign when Xᵢ≠0. At a pole the algebra permits any Sᵢ. Choosing either sign there assigns the observation to one of its two equidistant endpoints. Write A for (1−|y|)W[L²]≤2W[(Y−y)²] and B for 2h(hW[S]−W[X])=2yW[S(Y−y)]+W[SL²].

**Theorem 1.1 (Sharp pointwise concentration and signed rounding error).**

$$(P(C) \Leftrightarrow 2 \le C(1 - \lvert y\rvert)) \land A \land B$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/PhaseEndpointConcentration.sharp_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract the two circle equations and factor to obtain (|u|+h)(|u|−h)=−(v+y)(v−y). The denominator is at least h and |v+y|≤1+|y|. Squaring and using h²=(1−|y|)(1+|y|) gives L²≤2(v−y)²/(1−|y|). The pole at v=1 when y≥0 or v=−1 when y<0 attains this ratio. Consequently P(C) is equivalent to C(1−|y|)≥2. Multiplying by the nonnegative weights gives A. The exact pointwise identity 2h(|u|−h)+2y(v−y)=−L², multiplied by wᵢSᵢ and summed, gives B.

For a probability law with mean (x,y), the centered second-harmonic deficit is δ=1−x²−y²−E[(X−x)²−(Y−y)²]=2E[(Y−y)²]. Thus E[L²]≤δ/(1−|y|). With S taking values ±1 and p̂=P(S=−1), the reference chord has p=(h−x)/(2h) at its negative endpoint. Identity B becomes 4h²(p−p̂)=2yE[S(Y−y)]+E[SL²]. At y=0 this yields |p−p̂|≤δ/4. For example, assign equal masses to the two vertical poles and break both ties toward the negative endpoint. Then δ=2, p=1/2, and p̂=1, attaining the bound.

In the six-prime phase readout the declaration riemannHypothesis : RiemannHypothesis exported by the module D5.S3.Zeros.GRH supplies the critical-line real part for the normalized prime phases. After fixing the observation frame and a height-independent spatial rotation law, this geometric estimate quantifies the concentration forced by a measured near-extremal second harmonic. The sharpness family for normalized fixed-height laws and exact rational checks are given in the accompanying written calculation. https://github.com/the-omega-institute/trureturing/issues/38395#issuecomment-7349352575

## References

- Truth anchor: `D5/S3/Observer/Conditioning/PhaseEndpointConcentration.sharp_stability`
