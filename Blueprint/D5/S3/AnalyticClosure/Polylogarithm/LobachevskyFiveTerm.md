# The Lobachevsky integral and the Bloch–Wigner five-term identity

## Abstract

The Lobachevsky integral and the Bloch–Wigner five-term identity.

**Definition 1.1 (Logarithmic sine kernel).**

$$\forall ( x : \mathbb {R} ) , \operatorname{logSine} ( x ) = \operatorname{log} ( 2 \cdot \operatorname{sin} ( x ) )$$

*Formalization.* `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.logSine` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The total real logarithm has the same value at the absolute value of its argument.

**Definition 1.2 (Lobachevsky function).**

$$\forall ( x : \mathbb {R} ) , \operatorname{lobachevsky}(x) = - \int_{0}^{x} \operatorname{logSine}(u) du$$

*Formalization.* `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The oriented integral is normalized at zero. The integrand is log of the absolute value of twice the sine.

**Theorem 1.3 (Normalization).**

$$\operatorname{lobachevsky} ( 0 ) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The interval has coinciding endpoints.

**Theorem 1.4 (Half period integral).**

$$\operatorname{lobachevsky} ( \pi / 2 ) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_pi_div_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The log-sine integral on the first quadrant cancels the constant log two.

**Theorem 1.5 (Full period integral).**

$$\operatorname{lobachevsky} ( \pi ) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_pi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The mean of the kernel over one period is zero.

**Theorem 1.6 (Oddness).**

$$\forall ( x : \mathbb {R} ) , \operatorname{lobachevsky} ( - x ) = - \operatorname{lobachevsky} ( x )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reflection reverses the oriented integral.

**Theorem 1.7 (Periodicity).**

$$\forall ( x : \mathbb {R} ) , \operatorname{lobachevsky} ( x + \pi ) = \operatorname{lobachevsky} ( x )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_periodic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The kernel is pi-periodic and has zero mean.

**Theorem 1.8 (Continuity).**

$$\operatorname{Continuous} ( \operatorname{lobachevsky} )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.continuous_lobachevsky` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Interval integrability yields continuity of the primitive.

**Theorem 1.9 (Derivative away from the sine zeros).**

$$\forall ( x : \mathbb {R} ) , \operatorname{sin} ( x ) \neq 0 \implies \operatorname{HasDerivAt} ( \operatorname{lobachevsky} , - \operatorname{logSine} ( x ) , x )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_hasDerivAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fundamental theorem of calculus applies at each nonsingular angle.

**Theorem 1.10 (Duplication).**

$$\forall ( x : \mathbb {R} ) , \operatorname{lobachevsky} ( 2 \cdot x ) = 2 \cdot ( \operatorname{lobachevsky} ( x ) + \operatorname{lobachevsky} ( x + \pi / 2 ) )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_duplication` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sine product gives equality of integrable kernels almost everywhere.

**Theorem 1.11 (Triplication).**

$$\forall ( x : \mathbb {R} ) , \operatorname{lobachevsky} ( 3 \cdot x ) = 3 \cdot ( \operatorname{lobachevsky} ( x ) + \operatorname{lobachevsky} ( x + \pi / 3 ) + \operatorname{lobachevsky} ( x + 2 \cdot \pi / 3 ) )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_triplication` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three-factor sine product yields the equality on the whole real line.

**Definition 1.12 (Bloch–Wigner angle expression).**

$$\forall ( z : \mathbb {C} ) , \operatorname{blochWigner} ( z ) = \operatorname{lobachevsky} ( \operatorname{arg} ( z ) ) + \operatorname{lobachevsky} ( \operatorname{arg} ( 1 - z ) - \operatorname{arg} ( z ) ) - \operatorname{lobachevsky} ( \operatorname{arg} ( 1 - z ) )$$

*Formalization.* `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Don Zagier (2007). *The Dilogarithm Function*. DOI: [10.1007/978-3-540-30308-4_1](https://doi.org/10.1007/978-3-540-30308-4_1). URL: <https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-30308-4_1/fulltext.pdf>.

*Commentary.*

The principal arguments give the real-angle description of the Bloch–Wigner function, including zero and one by the total argument convention.

**Theorem 1.13 (Value at zero).**

$$\operatorname{blochWigner} ( 0 ) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The angle formula evaluates to zero.

**Theorem 1.14 (Value at one).**

$$\operatorname{blochWigner} ( 1 ) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The angle formula evaluates to zero.

**Theorem 1.15 (Reflection).**

$$\forall ( z : \mathbb {C} ) , \operatorname{blochWigner} ( 1 - z ) = - \operatorname{blochWigner} ( z )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_one_sub` (`✓ std3`). ∎

*Citation.* Don Zagier (2007). *The Dilogarithm Function*. DOI: [10.1007/978-3-540-30308-4_1](https://doi.org/10.1007/978-3-540-30308-4_1). URL: <https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-30308-4_1/fulltext.pdf>.

*Commentary.*

Exchange the two principal arguments and use oddness.

**Theorem 1.16 (Nonreal point).**

$$\forall ( z : \mathbb {C} ) , \operatorname{im} ( z ) \neq 0 \implies z \neq 0$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.complex_ne_zero_of_im_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero imaginary part implies a nonzero complex point.

**Theorem 1.17 (Bloch–Wigner path derivative).**

$$\forall ( f : \mathbb {R} \to \mathbb {C} ) , \forall ( v : \mathbb {C} ) , \forall ( t : \mathbb {R} ) , \operatorname{HasDerivAt} ( f , v , t ) \land \operatorname{im} ( f ( t ) ) \neq 0 \implies \operatorname{HasDerivAt} ( r \mapsto \operatorname{blochWigner} ( f ( r ) ) , \operatorname{log} ( \operatorname{norm} ( f ( t ) ) ) \cdot \operatorname{im} ( ( - v ) / ( 1 - f ( t ) ) ) - \operatorname{log} ( \operatorname{norm} ( 1 - f ( t ) ) ) \cdot \operatorname{im} ( v / f ( t ) ) , t )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_hasDerivAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three log-sine derivatives reduce to the difference of two log-norm and argument differential products.

**Definition 1.18 (Five-term residual).**

$$\forall ( x y : \mathbb {C} ) , \operatorname{fiveTermResidual} ( x , y ) = \operatorname{blochWigner} ( x ) + \operatorname{blochWigner} ( y ) - \operatorname{blochWigner} ( x \cdot y ) - \operatorname{blochWigner} ( x \cdot ( 1 - y ) / ( 1 - x \cdot y ) ) - \operatorname{blochWigner} ( y \cdot ( 1 - x ) / ( 1 - x \cdot y ) )$$

*Formalization.* `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.fiveTermResidual` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The residual is expressed using the total complex field division.

**Theorem 1.19 (Stationary residual).**

$$\forall ( f g : \mathbb {R} \to \mathbb {C} ) , \forall ( a b : \mathbb {C} ) , \forall ( t : \mathbb {R} ) , \operatorname{HasDerivAt} ( f , a , t ) \land \operatorname{HasDerivAt} ( g , b , t ) \land \operatorname{im} ( f ( t ) ) \neq 0 \land \operatorname{im} ( g ( t ) ) \neq 0 \land \operatorname{im} ( f ( t ) \cdot g ( t ) ) \neq 0 \land \operatorname{im} ( f ( t ) \cdot ( 1 - g ( t ) ) / ( 1 - f ( t ) \cdot g ( t ) ) ) \neq 0 \land \operatorname{im} ( g ( t ) \cdot ( 1 - f ( t ) ) / ( 1 - f ( t ) \cdot g ( t ) ) ) \neq 0 \implies \operatorname{HasDerivAt} ( r \mapsto \operatorname{fiveTermResidual} ( f ( r ) , g ( r ) ) , 0 , t )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.fiveTermResidual_hasDerivAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An alternating bilinear expression in the logarithmic differential data cancels when all five arguments are nonreal.

**Theorem 1.20 (Two pi period).**

$$\forall ( x : \mathbb {R} ) , \operatorname{lobachevsky} ( x + 2 \cdot \pi ) = \operatorname{lobachevsky} ( x )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_periodic_two_pi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The period applied twice permits descent to the angle quotient.

**Theorem 1.21 (Subtracting a period).**

$$\forall ( x : \mathbb {R} ) , \operatorname{lobachevsky} ( x - \pi ) = \operatorname{lobachevsky} ( x )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_sub_pi` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Shift the periodic identity by one period.

**Theorem 1.22 (Conjugation).**

$$\forall ( z : \mathbb {C} ) , \operatorname{blochWigner} ( \operatorname{conj} ( z ) ) = - \operatorname{blochWigner} ( z )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_conj` (`✓ std3`). ∎

*Citation.* Don Zagier (2007). *The Dilogarithm Function*. DOI: [10.1007/978-3-540-30308-4_1](https://doi.org/10.1007/978-3-540-30308-4_1). URL: <https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-30308-4_1/fulltext.pdf>.

*Commentary.*

The angle quotient removes principal-branch discontinuities.

**Theorem 1.23 (Real arguments).**

$$\forall ( x : \mathbb {R} ) , \operatorname{blochWigner} ( x ) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_ofReal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The embedded real line has vanishing Bloch–Wigner expression.

**Theorem 1.24 (Global continuity).**

$$\operatorname{Continuous} ( \operatorname{blochWigner} )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.continuous_blochWigner` (`✓ std3`). ∎

*Citation.* Don Zagier (2007). *The Dilogarithm Function*. DOI: [10.1007/978-3-540-30308-4_1](https://doi.org/10.1007/978-3-540-30308-4_1). URL: <https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-30308-4_1/fulltext.pdf>.

*Commentary.*

Continuity at zero and one follows by cancellation and uniform continuity of the periodic angular function.

**Theorem 1.25 (Five-term identity on the stated domain).**

$$\forall ( x y : \mathbb {C} ) , \operatorname{im} ( x ) \neq 0 \land \operatorname{im} ( y ) \neq 0 \land \operatorname{im} ( x \cdot y ) \neq 0 \land \operatorname{im} ( x \cdot ( 1 - y ) / ( 1 - x \cdot y ) ) \neq 0 \implies \operatorname{fiveTermResidual} ( x , y ) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.fiveTermResidual_eq_zero` (`✓ std3`). ∎

*Citation.* Don Zagier (2007). *The Dilogarithm Function*. DOI: [10.1007/978-3-540-30308-4_1](https://doi.org/10.1007/978-3-540-30308-4_1). URL: <https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-30308-4_1/fulltext.pdf>.

*Commentary.*

Follow a radial path to zero. The derivative vanishes off a finite exceptional set, and continuity gives the equality at the endpoint.

**Theorem 1.26 (Inversion).**

$$\forall ( z : \mathbb {C} ) , \operatorname{blochWigner} ( \operatorname{inv} ( z ) ) = - \operatorname{blochWigner} ( z )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_inv` (`✓ std3`). ∎

*Citation.* Don Zagier (2007). *The Dilogarithm Function*. DOI: [10.1007/978-3-540-30308-4_1](https://doi.org/10.1007/978-3-540-30308-4_1). URL: <https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-30308-4_1/fulltext.pdf>.

*Commentary.*

The argument differences modulo the period give inversion symmetry.

**Definition 1.27 (Unit circle parametrization).**

$$\forall ( x : \mathbb {R} ) , \operatorname{circlePoint} ( x ) = \operatorname{exp} ( x \cdot \operatorname{imaginaryUnit} )$$

*Formalization.* `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.circlePoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The exponential parametrizes the circle by its angle, with imaginaryUnit denoting the complex imaginary unit.

**Theorem 1.28 (Circle addition).**

$$\forall ( x y : \mathbb {R} ) , \operatorname{circlePoint} ( x + y ) = \operatorname{circlePoint} ( x ) \cdot \operatorname{circlePoint} ( y )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.circlePoint_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exponential sends angle addition to multiplication.

**Theorem 1.29 (Real coordinate).**

$$\forall ( x : \mathbb {R} ) , \operatorname{re} ( \operatorname{circlePoint} ( x ) ) = \operatorname{cos} ( x )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.circlePoint_re` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real component is the cosine.

**Theorem 1.30 (Imaginary coordinate).**

$$\forall ( x : \mathbb {R} ) , \operatorname{im} ( \operatorname{circlePoint} ( x ) ) = \operatorname{sin} ( x )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.circlePoint_im` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The imaginary component is the sine.

**Theorem 1.31 (Unit circle identity).**

$$\forall ( x : \mathbb {R} ) , \operatorname{blochWigner} ( \operatorname{circlePoint} ( 2 \cdot x ) ) = 2 \cdot \operatorname{lobachevsky} ( x )$$

*Proof.* Machine-checked in Lean as `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_circlePoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Don Zagier (2007). *The Dilogarithm Function*. DOI: [10.1007/978-3-540-30308-4_1](https://doi.org/10.1007/978-3-540-30308-4_1). URL: <https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-30308-4_1/fulltext.pdf>.

*Commentary.*

The half-angle formula and duplication reduce the angle expression to twice the Lobachevsky integral.

## References

- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_circlePoint`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_conj`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_hasDerivAt`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_inv`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_ofReal`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_one`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_one_sub`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.blochWigner_zero`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.circlePoint`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.circlePoint_add`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.circlePoint_im`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.circlePoint_re`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.complex_ne_zero_of_im_ne_zero`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.continuous_blochWigner`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.continuous_lobachevsky`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.fiveTermResidual`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.fiveTermResidual_eq_zero`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.fiveTermResidual_hasDerivAt`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_duplication`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_hasDerivAt`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_neg`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_periodic`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_periodic_two_pi`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_pi`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_pi_div_two`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_sub_pi`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_triplication`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.lobachevsky_zero`
- Truth anchor: `D5/S3/AnalyticClosure/Polylogarithm/LobachevskyFiveTerm.logSine`
