# Nonvanishing of the Degree N + 1 Coefficient

## Abstract

Direct nonvanishing of the functional batch polynomial in even order

**Theorem 1.1 (All demand coefficients are nonzero).**

$$\forall P \in FiniteType,\; \forall I \in FiniteType,\; \forall H \in I \to \operatorname{Finset}\left(P\right),\; \forall ell \in Nat,\; \forall s \in Nat,\; 2 \le ell \Rightarrow \left(1 \le s \Rightarrow \left(\operatorname{card}\left(I\right) = \operatorname{projectiveCount}\left(2^{ell}, s\right) \Rightarrow \left(\forall c \in \operatorname{Finsupp}\left(P, Nat\right),\; \operatorname{weight}\left(c\right) = \operatorname{card}\left(I\right)+1 \Rightarrow \left(\neg \operatorname{coeff}\left(\operatorname{directCoefficientPolynomial}\left(H, 2^{ell}\right), c\right) = 0\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FunctionalBatch/Coefficient.directCoefficient_ne_zero_of_card_eq_projectiveCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Isaac Barouch Essayag, Aryeh Lev Zabokritskiy (2026). *The Functional Batch Conjecture And Its Extension To All Finite Fields*. URL: <https://arxiv.org/abs/2611.34382v1>.

*Commentary.*

Let N be the geometric sum of length s and ratio q = 2^ℓ, with ℓ at least two and s positive. The variables are indexed by a finite point type. An independent index type has N elements and specifies N subsets H of points. Let X be the sum of all variables and X_H the sum over H. The integer polynomial is X times the product of X − q X_H over the N subset indices. For every exponent vector of weight N + 1 its coefficient is nonzero.

The unshifted falling-factorial valuation bound is the binary characteristic instance of Essayag and Zabokritskiy, Lemma 3.5. The additional factor N + 1 has valuation exactly one because q is divisible by four. This gives a strict bound by ℓj for the valuation of (N + 1) falling j, for every positive j up to N.

Divide the degree N + 1 coefficient by its positive multinomial. Selecting no correction contributes one. A selection of j positive corrections has a factor (-q)^j, divided by (N + 1) falling j, times an integer product of falling factorials. The strict valuation bound lets an odd common denominator clear all corrections and leaves an odd numerator. Terms whose selected exponents exceed the demand contribute zero.

## References

- Truth anchor: `D5/S3/Combinatorics/FunctionalBatch/Coefficient.directCoefficient_ne_zero_of_card_eq_projectiveCount`
