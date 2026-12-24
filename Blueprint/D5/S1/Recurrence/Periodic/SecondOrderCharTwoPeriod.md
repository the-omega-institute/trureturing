# Periods of Second-Order Recurrences in Characteristic Two

## Abstract

A second-order recurrence over a ring of characteristic two has finite order exactly when the iterated squares of its coefficient are eventually periodic, with an explicit period bound.

Let R be an associative ring with identity and characteristic two. R need not be commutative or finite. For a coefficient A in R, the matrix with rows (0, 1) and (1, A) sends the pair (x(t-1), x(t)) to (x(t), x(t+1)), where x(t+1) = x(t-1) + A x(t). A power of this matrix equal to the identity is a common period of all orbits of the recurrence.

The ingredients are known. Over the field with two elements this recurrence defines the Fibonacci and Dickson polynomials, and with x = z + 1/z the n-th Dickson polynomial takes the value z^n + z^(-n) (Lidl and Niederreiter, Finite Fields; Zaidenberg, Periodic binary harmonic functions on lattices, arXiv:math-ph/0608027, Propositions 5.2 and 5.4). Martin, Odlyzko and Wolfram (Algebraic properties of cellular automata, 1984, Section 4E) treat second-order additive cellular automata of this kind and tabulate maximal periods for one of them. Chen and Peng (arXiv:2508.08621, Theorem 1.1 and Proposition 3.1) prove that the Dickson polynomials modulo x^q - x are periodic in the degree with period q^2 - 1 for even q; the two period bounds below can be deduced from this by a short argument. The searched sources do not state the bounds for the matrix over a general ring, or the criterion for finite order. No novelty is claimed.

**Theorem 1.1 (A period from eventually periodic squaring).**

$$\begin{aligned}\forall R, \operatorname{Ring}\left(R\right) \land \operatorname{CharP}\left(R, 2\right) \Rightarrow \forall A \in R,\\\forall s, k \in \mathbb{N}, A^{2^{s+k}}=A^{2^{s}} \Rightarrow\\\begin{pmatrix}0&1\\1&A\end{pmatrix}^{2^{s+1} (4^{k} - 1)}=1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/SecondOrderCharTwoPeriod.transition_pow_eq_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write M for the matrix. It is invertible, with inverse having rows (A, 1) and (1, 0), and the scalar matrix with entry A is the sum of M and its inverse. These two commute, so in characteristic two the power of A with exponent 2^j is the sum of the corresponding powers of M and its inverse. Put N = M^(2^s) and q = 2^k. The hypothesis becomes N^q + N^(-q) = N + N^(-1), and multiplication by N^q turns it into (N^(q-1) - 1)(N^(q+1) - 1) = 0.

Both factors divide N^(q^2-1) - 1 with commuting quotients, so the square of N^(q^2-1) - 1 is zero. In characteristic two that square is N^(2(q^2-1)) - 1, and q^2 = 4^k. The factor two cannot be dropped for general A: over the field with two elements, A = 0 satisfies the hypothesis with s = 0 and k = 1, and M is the swap, of order two, while 4 - 1 = 3 is odd. For k = 0 the exponent is zero.

**Theorem 1.2 (The sharper period for an invertible coefficient).**

$$\begin{aligned}\forall R, \operatorname{Ring}\left(R\right) \land \operatorname{CharP}\left(R, 2\right) \Rightarrow \forall A \in R, \operatorname{IsUnit}\left(A\right) \Rightarrow\\\forall s, k \in \mathbb{N}, A^{2^{s+k}}=A^{2^{s}} \Rightarrow\\\begin{pmatrix}0&1\\1&A\end{pmatrix}^{2^{s} (4^{k} - 1)}=1\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/SecondOrderCharTwoPeriod.transition_pow_eq_one_of_isUnit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keep N and q. The element E = N^(q^2-1) - 1 is annihilated by both N^(q-1) - 1 and N^(q+1) - 1, because E is a multiple of each and their product is zero. Hence it is annihilated by N^2 - 1 = (N^(q+1) - 1) - N^2 (N^(q-1) - 1).

The scalar matrix with entry A^(2^s) equals N + N^(-1), and multiplying it by N gives N^2 - 1. If A is a unit, N^2 - 1 is therefore a unit, and E = 0.

**Theorem 1.3 (Finite order and eventually periodic squaring).**

$$\begin{aligned}\forall R, \operatorname{Ring}\left(R\right) \land \operatorname{CharP}\left(R, 2\right) \Rightarrow \forall A \in R,\\(\exists n \in \mathbb{N}, 0 < n \land \begin{pmatrix}0&1\\1&A\end{pmatrix}^{n}=1) \iff\\(\exists s, k \in \mathbb{N}, 1 \le k \land A^{2^{s+k}}=A^{2^{s}})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/SecondOrderCharTwoPeriod.exists_transition_pow_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A repetition among the iterated squares gives a positive exponent by the first theorem; here k must be positive, since k = 0 imposes no condition on A.

Conversely, write a positive exponent n with M^n = 1 as 2^s b with b odd, and take k to be Euler's totient of b, so that b divides 2^k - 1. Then M^(2^(s+k)) = M^(2^s), and the same holds for the inverse. Adding the two identities gives the repetition for A. In a finite ring such a repetition always exists.

## References

- Truth anchor: `D5/S1/Recurrence/Periodic/SecondOrderCharTwoPeriod.exists_transition_pow_eq_one_iff`
- Truth anchor: `D5/S1/Recurrence/Periodic/SecondOrderCharTwoPeriod.transition_pow_eq_one`
- Truth anchor: `D5/S1/Recurrence/Periodic/SecondOrderCharTwoPeriod.transition_pow_eq_one_of_isUnit`
