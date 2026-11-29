# A Closed Secant Criterion for Cosine Jensen Polynomials

## Abstract

A closed secant bound controls every shift-zero cosine Jensen row of degree at least two.

**Theorem 1.1 (The closed threshold is sufficient in every degree).**

$$-\operatorname{exp}(t) \leq c, m > 0, c \operatorname{cos}(\frac{\pi}{m})^{m} \leq \operatorname{exp}(t) \Rightarrow \operatorname{Hyperbolic}(\operatorname{J}(m+1, 0))$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/CayleyLaguerre/CosineJensenSecant.cosine_jensen_secant_hyperbolic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here c and t are real, m is a natural number, and J(d,n) is the native binomial Jensen polynomial of the full Taylor derivatives at zero of exp(t) cos(z)+c. Hyperbolicity means that every zero of its complexification is real. For m>=3, a sufficient parameter range is c>=-exp(t) and c/exp(t) at most sec(pi/m) to the power m. Equality is included, so repeated real roots and the degree drop in odd rows require no perturbation argument.

Put p=J(m+1,0) and q=J(m,1). The binomial coefficient identities give p(z)-(z+i)q(z)=exp(t)(1+i*z)^m+c. If this expression vanishes, w=1+i*z satisfies w^m=-c/exp(t). For c>0, its principal argument has absolute value at least pi/m: otherwise the cosine of m times that argument would be strictly greater than minus one. Monotonicity of cosine then gives Re(w) at most norm(w) cos(pi/m). The assumed cutoff bounds the mth power of norm(w) cos(pi/m) by one, which forces Re(w)<=1, hence Im(z)>=0. For -exp(t)<=c<=0, the norm-power identity directly gives norm(w)<=1 and the same enclosure. The polar companion theorem now gives hyperbolicity of p. The condition m>0 excludes the zero polynomial at m=0 and c=-exp(t).

This is an unconditional finite-degree criterion for the cosine heat model. It proves sufficiency of the secant bound, without enumerating the roots of a power equation. Necessity of the cutoff, the actual theta source, and real-zero preservation for that source are separate questions. The model exp(t) cos(z)+c is discussed by Newman and Wu in section 3.2.1 of Constants of de Bruijn-Newman type in analytic number theory and statistical physics (https://arxiv.org/abs/1901.06596). No mathematical priority is asserted for the criterion.

The strict secant threshold is classical in cyclic feedback stability. Arcak and Sontag, Diagonal stability of a class of cyclic systems and its connection with the secant criterion, Automatica 42 (2006), 1531-1537, equations (2)-(3), give this threshold for cyclic matrices. With equal diagonal rates their characteristic polynomial becomes (1+s)^m+c/exp(t); substituting s=i*z identifies the strict half-plane condition. The argument above includes its closed boundary and connects it to the full Taylor Jensen row. The published text is available at https://sontaglab.org/FTPDIR/arcak_sontag_automatica06.pdf (doi:10.1016/j.automatica.2006.04.009).

## References

- Truth anchor: `D5/S3/Weil/CayleyLaguerre/CosineJensenSecant.cosine_jensen_secant_hyperbolic`
- Dependency: [D5/S3/Weil/CayleyLaguerre/CosineJensenHeatObstruction](CosineJensenHeatObstruction.md)
- Dependency: [D5/S3/Weil/CayleyLaguerre/PolarDerivativeHalfPlane](PolarDerivativeHalfPlane.md)
