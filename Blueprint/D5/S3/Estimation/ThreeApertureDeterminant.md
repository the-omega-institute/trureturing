# The determinant of three aperture readings

## Abstract

When do three aperture levels distinguish sharing from the unknown aperture in a finite height law?

At aperture a+i d a height y gives binary success probability y/(y+a+i d). Let Rᵢ be its mean under a finite probability law w on nonnegative heights. The aperture and its increment are positive. With probability κ the three settings share a single sampled height. Otherwise their heights are independent draws from the same law. The regime is selected independently of the heights. Conditional on the selected heights and regime, the three Bernoulli draws are independent and use the success probabilities above. Under this model the two covariance equations for the unknowns κ and κa/d have rows ((1−R₀)Rᵢ, −(R₀−Rᵢ)/i) for i=1,2. Their determinant is Δ=(1−R₀)[R₂(R₀−R₁)−R₁(R₀−R₂)/2]. The source also treats general positive random heights. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7318021642

Set H(y)=(y+a)(y+a+d)(y+a+2d), vᵢ=wᵢyᵢ/H(yᵢ), and S=ΣᵢΣⱼ vᵢvⱼ(yᵢ−yⱼ)². Write P for the presence of two distinct strictly positive heights with strictly positive weights. The support may also contain zero, and several indices may carry the same height.

**Theorem 1.1 (A squared-difference formula and the exact nonsingularity criterion).**

$$\Delta = K S \land (0 < \Delta \iff P)$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/ThreeApertureDeterminant.determinant_calibration` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here K=(1−R₀)d²/2. It is positive because every height has success probability below one and the weights have unit mass. Using the atom weights vᵢ, form the three moments B=Σᵢvᵢ, M=Σᵢvᵢyᵢ and T=Σᵢvᵢyᵢ². Multiplying each aperture denominator out gives R₀=T+(2a+3d)M+(a+d)(a+2d)B, R₁=T+(2a+2d)M+a(a+2d)B, and R₂=T+(2a+d)M+a(a+d)B. Substitution leaves Δ=(1−R₀)d²(BT−M²), while expanding the squares gives S=2(BT−M²).

Every summand in S is nonnegative. A pair contributes strictly positively precisely when both weights and both heights are positive and the heights differ. Thus a distribution supported on zero and a single positive height can be nonconstant and still have singular pair equations. For equal weights at heights 1 and 2 with a=2 and d=1 the determinant is 7/172800. Singularity concerns these two pair-covariance equations. Higher-order observations can carry additional information. When the rows are nonsingular the two covariance equations determine κ and κa/d, and for κ>0 their ratio recovers a/d. A known d then gives a.

## References

- Truth anchor: `D5/S3/Estimation/ThreeApertureDeterminant.determinant_calibration`
