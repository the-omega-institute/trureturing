# Characteristic Factor Language

## Abstract

Factor complexity and true-letter frequency determine a Sturmian language.

**Theorem 1.1 (All factors occur in the characteristic word).**

$$\forall(\alpha:\mathbb{R})(u:\mathbb{N}\to\operatorname{Bool}),\operatorname{Irrational}(\alpha)\longrightarrow0<\alpha\longrightarrow\alpha<1\longrightarrow(\lim_{n\to\infty}\frac{\operatorname{factorTrueCount}(u,0,n)}{n}=\alpha)\longrightarrow(\forall(n:\mathbb{N}),\lvert\operatorname{wordFactorSet}(u,n)\rvert=n+1)\longrightarrow(\forall(n:\mathbb{N}),\operatorname{wordFactorSet}(u,n)=\operatorname{wordFactorSet}(\operatorname{lowerMechanicalWord}(\alpha,\alpha),n))$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Complexity/SturmianFactorLanguage.characteristic_factor_language_of_complexity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let α be irrational with 0 < α < 1. A one-sided binary word with true-letter frequency α and exactly n + 1 factors at every length n has the same factors as the characteristic lower mechanical word of slope α. Balance bounds each window count within one of its length times α. Thus the two languages are jointly balanced. Distinct right-special factors of the same length would give two windows with the same interior and opposite repeated end letters. This rules out a new extension at each length, using the right-special factor already present in the characteristic word.

## References

- Truth anchor: `D5/S1/Words/Complexity/SturmianFactorLanguage.characteristic_factor_language_of_complexity`
- Dependency: [D5/S1/Words/Complexity/SturmianBalance](SturmianBalance.md)
- Dependency: [D5/S1/Words/Mechanical/MechanicalDensity](../Mechanical/MechanicalDensity.md)
- Dependency: [D5/S1/Words/Mechanical/MechanicalFactorComplexity](../Mechanical/MechanicalFactorComplexity.md)
