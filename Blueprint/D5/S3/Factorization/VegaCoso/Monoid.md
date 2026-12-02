# Lifting arbitrary fixed-one factorizations

## Abstract

Every fixed-one factorization of a realized polynomial lifts to a factorization in the integral polynomial ring.

**Theorem 1.1 (Lifting arbitrary fixed-one factorizations).**

$$\begin{aligned}\forall d: M, \forall e: M, \forall p: \mathbb{Z}[Y], \operatorname{LaurentNonneg}(\operatorname{symmetricEval}(p)) \Rightarrow \operatorname{val}(d) \cdot \operatorname{val}(e) = \operatorname{realize}(p) \Rightarrow\\\exists q: \mathbb{Z}[Y], \exists r: \mathbb{Z}[Y], \operatorname{val}(d) = \operatorname{realize}(q) \land \operatorname{val}(e) = \operatorname{realize}(r) \land \operatorname{LaurentNonneg}(\operatorname{symmetricEval}(q)) \land \operatorname{LaurentNonneg}(\operatorname{symmetricEval}(r))\\\land 0 < \operatorname{eval}(q, 2) \land 0 < \operatorname{eval}(r, 2) \land q \cdot r = p\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/VegaCoso/Monoid.realize_factorization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

M is the symmetric odd-augmentation submonoid on all real exponents. The function val forgets the subtype proof. Realization substitutes X + X⁻¹ for Y, takes natural coefficients and then includes the integer exponent lattice into the reals.

## References

- Truth anchor: `D5/S3/Factorization/VegaCoso/Monoid.realize_factorization`
- Dependency: [D5/S3/Factorization/VegaCoso/RealLift](RealLift.md)
