# The step law of the rational moments on the three-sphere

## Abstract

The factorial moments of the four coordinates on the unit three-sphere are positive and satisfy an exact step law in each coordinate, the four neighbouring moments add up to the moment, and the moment functional does not change under multiplication by the squared norm.

For natural numbers a, b, c and d with sum m, the rational number H(a, b, c, d) is (2a)! (2b)! (2c)! (2d)! divided by 4^m (m + 1)! a! b! c! d!. It is the moment of the monomial with the exponents 2a, 2b, 2c and 2d in the four coordinates w, x, y and z. The theorems are about this formula. They do not mention an integral or the number π.

A sum P of finitely many monomials in w, x, y and z with rational coefficients has the value E(P). It is the sum of the coefficients times the moments of the monomials, where a monomial with an odd exponent has the moment 0. The letter S stands for w² + x² + y² + z².

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (One step in each coordinate).**

$$\operatorname{H}\left(0, 0, 0, 0\right) = 1 \land \left(\forall a \in \mathbb{N}, b \in \mathbb{N}, c \in \mathbb{N}, d \in \mathbb{N},\; \left(\left(\left(0 < \operatorname{H}\left(a, b, c, d\right) \land \operatorname{H}\left(a + 1, b, c, d\right) = \operatorname{H}\left(a, b, c, d\right) \cdot \frac{2 \cdot a + 1}{2 \cdot {(a + b + c + d + 2)}}\right) \land \operatorname{H}\left(a, b + 1, c, d\right) = \operatorname{H}\left(a, b, c, d\right) \cdot \frac{2 \cdot b + 1}{2 \cdot {(a + b + c + d + 2)}}\right) \land \operatorname{H}\left(a, b, c + 1, d\right) = \operatorname{H}\left(a, b, c, d\right) \cdot \frac{2 \cdot c + 1}{2 \cdot {(a + b + c + d + 2)}}\right) \land \operatorname{H}\left(a, b, c, d + 1\right) = \operatorname{H}\left(a, b, c, d\right) \cdot \frac{2 \cdot d + 1}{2 \cdot {(a + b + c + d + 2)}}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HaarMoments/StepLaw.haar_moment_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The value at 0, 0, 0, 0 and the four steps determine all moments.

The clauses are Omega.Harmonic.PiFreeHaar.haarMonomial_zero, haarMonomial_pos, haarMonomial_succ_first, haarMonomial_succ_second, haarMonomial_succ_third and haarMonomial_succ_fourth.

**Theorem 1.2 (The four neighbouring moments add up to the moment).**

$$\forall a \in \mathbb{N}, b \in \mathbb{N}, c \in \mathbb{N}, d \in \mathbb{N},\; \operatorname{H}\left(a + 1, b, c, d\right) + \operatorname{H}\left(a, b + 1, c, d\right) + \operatorname{H}\left(a, b, c + 1, d\right) + \operatorname{H}\left(a, b, c, d + 1\right) = \operatorname{H}\left(a, b, c, d\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HaarMoments/StepLaw.haar_moment_direction_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the counterpart for the moments of w² + x² + y² + z² = 1.

This is Omega.Harmonic.PiFreeHaar.haarMonomial_direction_sum.

**Theorem 1.3 (Factors of the squared norm do not change the value).**

$$\left(\forall P \in Sums,\; \forall n \in \mathbb{N},\; \operatorname{E}\left(P \cdot S^{n}\right) = \operatorname{E}\left(P\right)\right) \land \left(\forall P \in Sums, Q \in Sums,\; \forall m \in \mathbb{N}, n \in \mathbb{N},\; P \cdot S^{m} = Q \cdot S^{n} \Rightarrow \operatorname{E}\left(P\right) = \operatorname{E}\left(Q\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HaarMoments/StepLaw.haar_expectation_norm_invariant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equation between P S^m and Q S^n means that every monomial has the same total coefficient on both sides. The theorem does not say that two sums with the same values at all points of the sphere satisfy such an equation.

The clauses are Omega.Harmonic.PiFreeHaar.MonomialSum.expectation_mulNormSqPow and expectation_spherical.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HaarMoments/StepLaw.haar_expectation_norm_invariant`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HaarMoments/StepLaw.haar_moment_direction_sum`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HaarMoments/StepLaw.haar_moment_step`
