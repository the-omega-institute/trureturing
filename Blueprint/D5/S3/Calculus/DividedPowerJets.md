# Divided-power jets over commutative rings

## Abstract

Coefficient tuples over a commutative ring form truncated jets that read Hasse derivatives without division.

Let R be a commutative ring and n a natural number. A jet of order n is a tuple of coefficients in degrees 0 through n. Addition is coordinatewise and multiplication is the Cauchy product with all degrees above n discarded. The increment is the jet whose only nonzero entry is a one in degree one, and h denotes it below. A scalar x is identified with the jet having constant term x. The Hasse derivative of order k sends X^m to binomial(m,k) X^(m-k); it is written with a bracketed exponent.

**Theorem 1.1 (The truncated polynomial ring in coordinates).**

$$\begin{aligned}\exists e\in \operatorname{AlgIso}_{R}(J_{n}(R), R[X]/(X^{n+1})),\\e(a)=[\sum_{i=0}^{n} a_{i}X^{i}], e^{-1}([P])_{i}=[X^{i}]P,\\h^{n+1}=0, a=\sum_{i=0}^{n} a_{i}h^{i}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Calculus/DividedPowerJets.jet_presentation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The isomorphism sends a tuple to the class of the polynomial with those coefficients. Its inverse reads the coefficients of any representative. The convolution law is respected because two polynomials have the same class exactly when their coefficients agree through degree n. The increment corresponds to X, so its power of order n+1 vanishes and its lower powers are coordinates.

**Theorem 1.2 (Evaluation of a polynomial at an arbitrary jet).**

$$P(v)_{k}=\sum_{j=0}^{k} P^{[j]}(v_{0}) ((v-v_{0})^{j})_{k}$$

*Proof.* Machine-checked in Lean as `D5/S3/Calculus/DividedPowerJets.aeval_jet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write v as its constant term plus d. Translate P by the constant term and evaluate at d. Its coefficients are the Hasse derivatives there. The jet d has no constant term, so its power of order j starts in degree j and only orders up to k contribute in degree k. In degree two this gives P'(v_0) v_2 + P^[2](v_0) v_1^2.

**Theorem 1.3 (The Taylor readout).**

$$P(x+h)_{k}=P^{[k]}(x), 0\le k\le n$$

*Proof.* Machine-checked in Lean as `D5/S3/Calculus/DividedPowerJets.aeval_add_increment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluation at x+h reads the value and every Hasse derivative through order n. No factorial is inverted: the coefficient of order two is the divided derivative itself, and twice it is the ordinary second derivative.

**Theorem 1.4 (The chain rule for Hasse derivatives).**

$$(P\circ Q)^{[k]}=\sum_{j=0}^{k} (P^{[j]}\circ Q) [T^{k}](\sum_{i=1}^{k} Q^{[i]}T^{i})^{j}$$

*Proof.* Machine-checked in Lean as `D5/S3/Calculus/DividedPowerJets.hasseDeriv_comp_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluate the composite at the jet X+h over the polynomial ring R[X]. Direct evaluation reads the Hasse derivative of the composite. Evaluating Q first gives a jet with constant term Q, and evaluation of P at that jet gives the sum. In order two the identity reads (P o Q)^[2] = (P^[2] o Q) (Q')^2 + (P' o Q) Q^[2].

**Theorem 1.5 (When ordinary derivatives suffice).**

$$\begin{aligned}(\forall P,Q\in R[X], P^{(k)}=Q^{(k)} \Rightarrow P^{[k]}=Q^{[k]})\\\Leftrightarrow (\forall r\in R, k!r=0 \Rightarrow r=0)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Calculus/DividedPowerJets.iterate_derivative_determines_hasseDeriv_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The derivative of order k is k! times the Hasse derivative, which gives sufficiency. If k! r=0, the polynomials r X^k and 0 have equal derivatives of order k, while their Hasse derivatives are r and 0. Over a ring of characteristic two, X^2 therefore has zero second derivative and second Hasse derivative one.

**Theorem 1.6 (The finite inverse series).**

$$ua_{0}=1 \Rightarrow a u\sum_{j=0}^{n} (-u(a-a_{0}))^{j}=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Calculus/DividedPowerJets.mul_inverse_formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After scaling by u the jet is 1-d, where d has no constant term and its power of order n+1 vanishes. The finite geometric series is therefore an exact inverse. Only the constant term is inverted.

**Theorem 1.7 (Units are detected by the constant term).**

$$\operatorname{IsUnit}(a) \Leftrightarrow \operatorname{IsUnit}(a_{0})$$

*Proof.* Machine-checked in Lean as `D5/S3/Calculus/DividedPowerJets.isUnit_iff_isUnit_coeff_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reading the constant term is a ring homomorphism, so units have unit constant terms. The finite inverse series supplies the converse.

**Theorem 1.8 (The number of units).**

$$\operatorname{card}(J_{n}(R)^{\times})=\operatorname{card}(R^{\times}) \operatorname{card}(R)^{n}$$

*Proof.* Machine-checked in Lean as `D5/S3/Calculus/DividedPowerJets.card_units` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A unit is given by a unit constant term and n unrestricted higher coefficients. The equality is an equality of natural-number cardinalities, which are zero for infinite types; no finiteness of R is assumed.

## References

- Truth anchor: `D5/S3/Calculus/DividedPowerJets.aeval_add_increment`
- Truth anchor: `D5/S3/Calculus/DividedPowerJets.aeval_jet`
- Truth anchor: `D5/S3/Calculus/DividedPowerJets.card_units`
- Truth anchor: `D5/S3/Calculus/DividedPowerJets.hasseDeriv_comp_eq_sum`
- Truth anchor: `D5/S3/Calculus/DividedPowerJets.isUnit_iff_isUnit_coeff_zero`
- Truth anchor: `D5/S3/Calculus/DividedPowerJets.iterate_derivative_determines_hasseDeriv_iff`
- Truth anchor: `D5/S3/Calculus/DividedPowerJets.jet_presentation`
- Truth anchor: `D5/S3/Calculus/DividedPowerJets.mul_inverse_formula`
