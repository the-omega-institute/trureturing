# Divided-power jets

## Abstract

Truncated jets read Hasse derivatives without division and give their chain rule in every order.

Let R be a commutative semiring and n a natural number. The jets of order n are the tuples $a=(a_{i})_{0\le i\le n}$ of elements of R. They form a set $J_{n}(R)$, and a subscript on a jet always reads the coefficient in that degree. Addition is coordinatewise. Multiplication is the Cauchy product with all degrees above n discarded: $(ab)_{k}=\sum_{i=0}^{k} a_{i}b_{k-i}$ for k at most n. The increment h has a one in degree one and zeros elsewhere; for n=0 there is no degree one and h is zero. An element r of R is identified with the jet having constant term r and no other terms.

Throughout, P and Q are polynomials over R, r and x are elements of R, and d is a jet of order n. Here $\operatorname{coeff}_{i}(P)$ is the coefficient of P in degree i, and $P^{[k]}$ is its Hasse derivative of order k. The Hasse derivative is additive and sends $cX^{m}$ to $\operatorname{binom}(m,k)cX^{m-k}$, or to zero when m is less than k.

**Theorem 1.1 (Coefficients as values at the increment).**

$$P(h)_{i}=\operatorname{coeff}_{i}(P), 0\le i\le n$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/DividedPowerJets.aeval_increment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Truncating the coefficients of a polynomial is a homomorphism onto the jets. It sends X to h, so it is evaluation at h.

**Theorem 1.2 (Evaluation at an arbitrary jet).**

$$d_{0}=0 \Rightarrow P(r+d)_{k}=\sum_{j=0}^{k} P^{[j]}(r) (d^{j})_{k}, 0\le k\le n$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/DividedPowerJets.aeval_jet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Translate P by r and evaluate at d. The coefficients of the translate are the Hasse derivatives at r. The jet d has no constant term, so its power of order j starts in degree j and only orders up to k can contribute in degree k. Every jet has the form r+d with d of this kind. The hypothesis on d cannot be dropped: for P=X and k=0 the left side is r plus the constant term of d, while the right side is r. This remark is not formalized.

**Theorem 1.3 (The Taylor readout).**

$$P(x+h)_{k}=P^{[k]}(x), 0\le k\le n$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/DividedPowerJets.aeval_add_increment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluation at x+h reads the value and every Hasse derivative of order at most n, without inverting a factorial. Twice the second Hasse derivative is the ordinary second derivative. In characteristic two the square of X has zero second derivative, while its second Hasse derivative is one.

**Theorem 1.4 (The chain rule for Hasse derivatives).**

$$(P\circ Q)^{[k]}=\sum_{j=0}^{k} (P^{[j]}\circ Q) \operatorname{coeff}_{k}((\sum_{i=1}^{k} Q^{[i]}T^{i})^{j})$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/DividedPowerJets.hasseDeriv_comp_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here P and Q are polynomials over a commutative semiring, k is any order, and T is a polynomial variable over R[X]. Evaluate the composite at the jet X+h of order k over the semiring R[X]. Direct evaluation reads the Hasse derivative of the composite. Evaluating Q first gives a jet with constant term Q whose higher part is the displayed sum at T=h, and evaluating P at that jet gives the right side. Commutativity of R is used. Reading the same formula over a noncommutative ring, with P the square of X, Q=aX+bXX and k=1, the coefficient of XX is 3(ab+ba) on the left and 4ab+2ba on the right, so equality forces ab=ba. This hand computation is not formalized.

## References

- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/DividedPowerJets.aeval_add_increment`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/DividedPowerJets.aeval_increment`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/DividedPowerJets.aeval_jet`
- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/DividedPowerJets.hasseDeriv_comp_eq_sum`
