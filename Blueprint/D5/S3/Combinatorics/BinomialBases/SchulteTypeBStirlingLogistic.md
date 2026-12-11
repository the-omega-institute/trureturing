# Schulte's logistic type-B Stirling identity

## Abstract

The logistic equation has a unique rational formal power series solution. The type-B Stirling transform of the signed weights (-1)^k d_k/(k+1), where d_0 = 1 and d_k = (2k-1)!! for k >= 1, gives its doubled exponential coefficients, whose reduced numerators and denominators are determined at every index.

**Definition 1.1 (The highest power of two dividing n+1).**

$$\forall n \in \mathbb{N},\; \operatorname{sourceDenominator}\left(n\right) = (2)^{\operatorname{padicValNat}\left(2, n + 1\right)}$$

*Formalization.* `D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic.sourceDenominator` (`✓ std3`).

*Citation.* Werner Schulte (2024). *FORMULA conjecture in OEIS A198631*. URL: <https://oeis.org/A198631>.

*Commentary.*

OEIS A006519, NAME: “Highest power of 2 dividing n.” FORMULA: “a(n) = 2^A007814(n). - _R. J. Mathar_, Oct 25 2010”. Here padicValNat has base 2 and positive argument n+1.

**Definition 1.2 (The rational logistic series).**

$$\forall L \in \operatorname{PowerSeries}\left(\mathbb{Q}\right),\; \operatorname{IsSourceSeries}\left(L\right) \Leftrightarrow ((1 + \operatorname{PowerSeries.rescale}\left((-1:\mathbb{Q}), \operatorname{PowerSeries.exp}\left(\mathbb{Q}\right)\right)) \cdot L = 1)$$

*Formalization.* `D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic.IsSourceSeries` (`✓ std3`).

*Citation.* Werner Schulte (2024). *FORMULA conjecture in OEIS A198631*. URL: <https://oeis.org/A198631>.

*Commentary.*

OEIS A198631, NAME, revision 90: “Numerators of the rational sequence with e.g.f. 1/(1+exp(-x)).” PowerSeries.rescale (-1) substitutes -x in the exponential series over the rationals. Multiplication by 1+exp(-x) expresses the quotient without an assumed inverse. The factor 1+exp(-x) has constant coefficient 2.

**Definition 1.3 (The finite weighted transform).**

$$\forall n \in \mathbb{N},\; \operatorname{weightedSum}\left(n\right) = \sum_{k \in \operatorname{Finset.range}\left(n + 1\right)} (\frac{((\operatorname{match} k \operatorname{with} 0 \mapsto 1 \mid j + 1 \mapsto \operatorname{Nat.doubleFactorial}\left(2 \cdot j + 1\right):\mathbb{N}):\mathbb{C}) \cdot \operatorname{T}\left(1, 2, n, k\right) \cdot ((-1:\mathbb{C}))^{k}}{(k + 1:\mathbb{C})})$$

*Formalization.* `D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic.weightedSum` (`✓ std3`).

*Citation.* Werner Schulte (2024). *FORMULA conjecture in OEIS A198631*. URL: <https://oeis.org/A198631>.

*Commentary.*

OEIS A198631, FORMULA, revision 90: “Conjecture: r(n) = Sum_{k=0..n} A001147(k) * A039755(n, k) * (-1)^k / (k+1) where r(n) = a(n) / A006519(n+1) = (n!) * ([x^n] (2 / (1 + exp(-x)))), for n >= 0. - _Werner Schulte_, Feb 16 2024” T is D5.S3.Combinatorics.BinomialBases.MonicAnnihilatorStirlingTransform.T. At parameters 1 and 2 it is A039755. Its recurrence is T(n,k)=T(n-1,k-1)+(2*k+1)*T(n-1,k), with row zero the Kronecker delta. The A001147 weight is written directly by its two cases: “Double factorial of odd numbers: a(n) = (2*n-1)!! = 1*3*5*...*(2*n-1).” The empty product is 1, and index j+1 uses Nat.doubleFactorial (2*j+1). Finset.range (n+1) contains exactly 0 through n. Every denominator k+1 is nonzero in the complex numbers.

**Definition 1.4 (The full all-index assertion).**

$$claim \Leftrightarrow ((\exists L \in \operatorname{PowerSeries}\left(\mathbb{Q}\right),\; (\operatorname{IsSourceSeries}\left(L\right)) \land (\forall M \in \operatorname{PowerSeries}\left(\mathbb{Q}\right),\; (\operatorname{IsSourceSeries}\left(M\right)) \Rightarrow (M = L))) \land (\forall L \in \operatorname{PowerSeries}\left(\mathbb{Q}\right),\; (\operatorname{IsSourceSeries}\left(L\right)) \Rightarrow (\forall n \in \mathbb{N},\; (\operatorname{weightedSum}\left(n\right) = (((\operatorname{Nat.factorial}\left(n\right):\mathbb{Q}) \cdot \operatorname{PowerSeries.coeff}\left(n, 2 \cdot L\right):\mathbb{Q}):\mathbb{C})) \land (((\operatorname{Nat.factorial}\left(n\right):\mathbb{Q}) \cdot \operatorname{PowerSeries.coeff}\left(n, 2 \cdot L\right) = \frac{((\operatorname{Rat.num}\left((\operatorname{Nat.factorial}\left(n\right):\mathbb{Q}) \cdot \operatorname{PowerSeries.coeff}\left(n, L\right)\right):\mathbb{Z}):\mathbb{Q})}{(\operatorname{sourceDenominator}\left(n\right):\mathbb{Q})}) \land ((\operatorname{Rat.num}\left((\operatorname{Nat.factorial}\left(n\right):\mathbb{Q}) \cdot \operatorname{PowerSeries.coeff}\left(n, 2 \cdot L\right)\right) = \operatorname{Rat.num}\left((\operatorname{Nat.factorial}\left(n\right):\mathbb{Q}) \cdot \operatorname{PowerSeries.coeff}\left(n, L\right)\right)) \land (\operatorname{Rat.den}\left((\operatorname{Nat.factorial}\left(n\right):\mathbb{Q}) \cdot \operatorname{PowerSeries.coeff}\left(n, 2 \cdot L\right)\right) = \operatorname{sourceDenominator}\left(n\right)))))))$$

*Formalization.* `D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic.claim` (`✓ std3`).

*Citation.* Werner Schulte (2024). *FORMULA conjecture in OEIS A198631*. URL: <https://oeis.org/A198631>.

*Commentary.*

OEIS A198631, FORMULA, revision 90, has no page numbering: “Conjecture: r(n) = Sum_{k=0..n} A001147(k) * A039755(n, k) * (-1)^k / (k+1) where r(n) = a(n) / A006519(n+1) = (n!) * ([x^n] (2 / (1 + exp(-x)))), for n >= 0. - _Werner Schulte_, Feb 16 2024” The rational formal power series L satisfying the defining equation exists and is unique. Its n-th exponential coefficient is n! times PowerSeries.coeff n L. For every satisfying series and every natural index, the transform equality uses the canonical rational cast into the complex numbers and the normalization equality is in the rationals. The doubled coefficient's Rat.num equals the undoubled coefficient's signed numerator, and its Rat.den equals the highest power of two dividing n+1. Index zero and positive even indices are included.

**Theorem 1.5 (The unique logistic series, its transform and its reduced pair).**

$$(\exists L \in \operatorname{PowerSeries}\left(\mathbb{Q}\right),\; (\operatorname{IsSourceSeries}\left(L\right)) \land (\forall M \in \operatorname{PowerSeries}\left(\mathbb{Q}\right),\; (\operatorname{IsSourceSeries}\left(M\right)) \Rightarrow (M = L))) \land (\forall L \in \operatorname{PowerSeries}\left(\mathbb{Q}\right),\; (\operatorname{IsSourceSeries}\left(L\right)) \Rightarrow (\forall n \in \mathbb{N},\; (\operatorname{weightedSum}\left(n\right) = (((\operatorname{Nat.factorial}\left(n\right):\mathbb{Q}) \cdot \operatorname{PowerSeries.coeff}\left(n, 2 \cdot L\right):\mathbb{Q}):\mathbb{C})) \land (((\operatorname{Nat.factorial}\left(n\right):\mathbb{Q}) \cdot \operatorname{PowerSeries.coeff}\left(n, 2 \cdot L\right) = \frac{((\operatorname{Rat.num}\left((\operatorname{Nat.factorial}\left(n\right):\mathbb{Q}) \cdot \operatorname{PowerSeries.coeff}\left(n, L\right)\right):\mathbb{Z}):\mathbb{Q})}{(\operatorname{sourceDenominator}\left(n\right):\mathbb{Q})}) \land ((\operatorname{Rat.num}\left((\operatorname{Nat.factorial}\left(n\right):\mathbb{Q}) \cdot \operatorname{PowerSeries.coeff}\left(n, 2 \cdot L\right)\right) = \operatorname{Rat.num}\left((\operatorname{Nat.factorial}\left(n\right):\mathbb{Q}) \cdot \operatorname{PowerSeries.coeff}\left(n, L\right)\right)) \land (\operatorname{Rat.den}\left((\operatorname{Nat.factorial}\left(n\right):\mathbb{Q}) \cdot \operatorname{PowerSeries.coeff}\left(n, 2 \cdot L\right)\right) = \operatorname{sourceDenominator}\left(n\right))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic.result` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a198631-schulte-type-b-stirling-logistic` (proved) by `D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a198631-schulte-type-b-stirling-logistic","declaration_gid":"D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Werner Schulte (2024). *FORMULA conjecture in OEIS A198631*. URL: <https://oeis.org/A198631>.

*Commentary.*

The factor defining L is a unit with constant coefficient 2, which gives existence. Cancelling that nonzero factor between two solutions gives uniqueness. Writing E for exp(x), multiplication gives (E^2 - 1)(2L) = 2(E^2 - E). Mathlib's coefficient map carries this identity to the complex formal power series, preserving the ring operations, rescaling and the exponential series. The step-two polynomial difference evaluates the Newton moments from the endpoint values at 1 and 2. The existing monic Newton connection for the type-B Stirling triangle then evaluates the finite weighted transform. Sagan and Swanson's column exponential generating function is a related prior formula for this triangle. The rational coefficient recurrence gives dyadic denominators by induction. The Bernoulli-series identity and Mathlib's von Staudt–Clausen valuation at 2 give the exact denominator at odd indices. Dividing by 2 then preserves the signed numerator. At n = 0 the doubled coefficient is 1 and the undoubled coefficient is 1/2, giving the reduced pair (1, 1) for the doubled coefficient. At positive even indices both coefficients vanish and n+1 is odd, giving the reduced pair (0, 1).

## References

- Truth anchor: `D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic.IsSourceSeries`
- Truth anchor: `D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic.claim`
- Truth anchor: `D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic.result`
- Truth anchor: `D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic.sourceDenominator`
- Truth anchor: `D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic.weightedSum`
- Dependency: [D5/S1/Recurrence/Residue/IntegralEGFComposition](../../../S1/Recurrence/Residue/IntegralEGFComposition.md)
- Dependency: [D5/S3/Combinatorics/BinomialBases/MonicAnnihilatorStirlingTransform](MonicAnnihilatorStirlingTransform.md)
- Dependency: [D5/S3/Combinatorics/BinomialBases/SecondOrderStirlingTransform](SecondOrderStirlingTransform.md)
