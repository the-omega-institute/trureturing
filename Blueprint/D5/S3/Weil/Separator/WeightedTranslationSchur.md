# Weighted finite translations

## Abstract

A two-direction weighted row bounds complex translations and supplies a localized prime application.

Write M(f)=integral over the real line of normSq(f(x)), and C(f,t)=integral over the real line of f(x) conjugate(f(x-t)), with Lebesgue measure. The real weight w is measurable and nonnegative everywhere, and is strictly positive wherever f is nonzero. Ratios use the usual totalized real division; a zero denominator is multiplied by zero source mass.

**Theorem 1.1 (The scalar ground-state estimate).**

$$\forall I \in \operatorname{Type}\left(\right), s \in \operatorname{Finset}\left(I\right), d \in I \to Real, a \in I \to Real, f \in Real \to Complex, w \in Real \to Real, R \in Real,\; \left(\left(\forall i \in I,\; i \in s \Rightarrow 0 \le a\left(i\right)\right) \land \left(\operatorname{Continuous}\left(f\right) \land \left(\operatorname{HasCompactSupport}\left(f\right) \land \left(\left(\operatorname{Measurable}\left(w\right) \land \left(\forall x \in Real,\; 0 \le w\left(x\right) \land \left(f\left(x\right) \ne 0 \Rightarrow 0 < w\left(x\right)\right)\right)\right) \land \left(\forall x \in Real,\; f\left(x\right) \ne 0 \Rightarrow \sum_{i \in s} {a\left(i\right) \cdot \frac{w\left(x - d\left(i\right)\right) + w\left(x + d\left(i\right)\right)}{w\left(x\right)}} \le R\right)\right)\right)\right)\right) \Rightarrow 2 \cdot \sum_{i \in s} {a\left(i\right) \cdot \operatorname{Re}\left(\operatorname{C}\left(f, d\left(i\right)\right)\right)} \le R \cdot \operatorname{M}\left(f\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Separator/WeightedTranslationSchur.finite_translation_schur` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index type is arbitrary and the index set is finite. Shifts can be zero, signed or repeated. Only the coefficients in the set must be nonnegative. No sign assumption on R is needed. For two nonzero source values u,v and positive weights a,b, the difference between (b/a) normSq(u)+(a/b) normSq(v) and 2 Re(u conjugate(v)) equals normSq(bu-av)/(ab). If either source value vanishes the inequality follows from nonnegativity. Each directional weighted source density is bounded by R normSq(f), which supplies integrability without boundedness of w. The reverse density at x is the positive-direction density at x-d, so translation invariance retains both directions before applying the row bound. This is the scalar Schur method specialized to finitely many translations; no new general Schur principle or literature novelty is asserted.

For the original prime functional, let f be a WeilTestFunction, N a natural number, e a real number, and R real. Put A(N)=dyadicAddresses(N), S(N,e)=nCellSupport(N,e), and a(n)=vonMangoldt(n) times n to the power -1/2. Assume 2e<1/(2^(N-1)+1), using natural subtraction N-1, and tsupport(f) contained in S(N,e). Let w be measurable and nonnegative everywhere, with w(x)>0 wherever f(x) is nonzero. If, at every such x, the sum over n in A(N) of a(n)(w(x-log n)+w(x+log n))/w(x) is at most R, then Re primeTerm(convolutionSquare(f)) is at most R M(f).

The arithmetic localization theorem NCellPrimeLocalization.prime_term_eq_dyadic_addresses gives the exact finite sum over A(N). Substitute s=A(N), d(n)=log n and alpha(n)=a(n) in the translation estimate. The coefficients are nonnegative. Each original prime summand retains the samples at log n and -log n. Evenness of the convolution square makes its real part exactly 2 a(n) Re C(f,log n), including the original Mangoldt and inverse-square-root factors. This gives the stated inequality without RH or a common cell profile. The pointwise row bound is the only additional analytic premise.

Take N=5 and 2e<1/17. Write I(j)={x : (j-2)log 2-e <= x and x <= (j-2)log 2+e} for j=0,1,2,3,4, and assume tsupport(f) is contained in their union. Set b=(100,168,251,336,400), B(x)=sum_j b(j) indicator(I(j),x), and w(x)=exp(-x/2)B(x). The cells are disjoint because 2e<log 2. For x in I(i) and integer k, translation by k log 2 belongs to I(j) exactly when j=i+k. Hence B(x)=b(i)>0 wherever f(x) is nonzero, and the ground state is measurable and nonnegative on the whole real line. This includes the zero source and needs no positive lower bound on e.

For n>0, the product of n^(-1/2) with (w(x-log n)+w(x+log n))/w(x) is exactly (B(x-log n)+B(x+log n)/n)/B(x) when B(x) is nonzero. The surviving addresses are 2,4,8,16 and each Mangoldt factor is log 2. After division by log 2, the five rows are 171/80,719/336,536/251,719/336,171/80. Their maximum is 719/336. The translation theorem therefore gives Re primeTerm(convolutionSquare(f)) at most (log 2)(719/336)M(f), and log 2<7/10 gives the ceiling (719/480)M(f). This lies M(f)/480 below (3/2)M(f); a strict gap requires positive mass. Both translation directions and the native factor of two are retained. No common cell profile or RH assumption is used. The original Gamma and both pole contributions still require separate estimates for complete Weil positivity.

## References

- Truth anchor: `D5/S3/Weil/Separator/WeightedTranslationSchur.finite_translation_schur`
- Dependency: [D5/S3/Weil/Separator/NCellPrimeLocalization](NCellPrimeLocalization.md)
