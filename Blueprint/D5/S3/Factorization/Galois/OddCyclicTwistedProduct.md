# Odd cyclic twisted products

## Abstract

The exact norm-square obstruction and fixed-involution kernel for an odd cyclic action.

Let G be an arbitrary commutative group, tau a multiplicative automorphism and m a natural number. Assume tau^(2m+1)=1; this is a period, not necessarily the exact order. Write N(w)=product tau^i(w) for 0<=i<2m+1 and O(w)=product tau^(2i+1)(w) for 0<=i<m. In Lean, N is orbitNorm tau (2*m+1) and O is oddProduct tau m. No finiteness, field structure or unique square roots are assumed.

Pair the successive indices (1,2), (3,4), ..., (2m-1,2m). Multiplicativity gives O(w) tau(O(w)) w=N(w), including m=0. Shifting the full product by one index and using the period shows tau(N(w))=N(w). Also N(d tau(d))=N(d) tau(N(d))=N(d)^2. These identities supply the construction and the only obstruction.

**Theorem 1.1 (A constructive preimage).**

$$(\tau(r)=r\land r^{2}=N(w))\Rightarrow \frac{r}{O(w)}\cdot \tau(\frac{r}{O(w)})=w$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/Galois/OddCyclicTwistedProduct.explicit_preimage` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If r is fixed and r^2=N(w), set d=r/O(w). Then d tau(d)=r^2/(O(w) tau(O(w)))=w by the pairing identity. This construction itself does not require the period hypothesis.

**Theorem 1.2 (The exact image criterion).**

$$\tau^{2m+1}=1\Rightarrow ((\exists d,d\cdot \tau(d)=w)\iff (\exists r,\tau(r)=r\land r^{2}=N(w)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/Galois/OddCyclicTwistedProduct.exists_twisted_product_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Necessity takes r=N(d): the period makes this root fixed and the norm of d tau(d) is its square. Sufficiency uses the displayed quotient r/O(w). A square root in the fixed subgroup is the precise obstruction; neither odd period alone nor a root with no fixedness justification is asserted to suffice here.

**Theorem 1.3 (The exact kernel).**

$$\tau^{2m+1}=1\Rightarrow (d\cdot \tau(d)=1\iff (\tau(d)=d\land d^{2}=1))$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/Galois/OddCyclicTwistedProduct.twisted_product_eq_one_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When d tau(d)=1, multiplicativity gives O(d) tau(O(d))=1. Pairing therefore gives N(d)=d, so invariance of the norm makes d fixed. The original equation then says d^2=1. Conversely a fixed element with square one is in the kernel. Thus the kernel consists exactly of the fixed elements of order dividing two, including the identity.

**Theorem 1.4 (Bijectivity from bijective squaring).**

$$(\tau^{2m+1}=1\land \operatorname{Bijective}(x\mapsto x^{2}))\Rightarrow \operatorname{Bijective}(d\mapsto d\cdot \tau(d))$$

*Proof.* Machine-checked in Lean as `D5/S3/Factorization/Galois/OddCyclicTwistedProduct.bijective_twisted_product_of_bijective_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Surjective squaring supplies a root of N(w), and injective squaring forces that root to be fixed, since tau(r)^2=tau(N(w))=N(w)=r^2. For injectivity, the quotient of two preimages lies in the kernel, and injective squaring makes every element with square one equal to one. The group need not be finite.

Application to the Castello et al. arXiv:2501.03802v1 section 9(2) six-term-support search: take the multiplicative group of K=GF(4^17), sigma the 4-power Frobenius or its inverse, and tau=sigma^3. Then tau^17=1, so m=8 applies. Squaring in this finite characteristic-two field is bijective, hence d maps to w=d sigma^3(d) bijectively on nonzero elements; extending by zero gives a bijection on K. With d_i=sigma^i(d), this justifies w_i=d_i d_(i+3). The same reasoning applies to the stable binary subfield GF(2^17). This is the group-theoretic change of variable used in the coefficient elimination, not a proof of the remaining Ore remainder equations, exact support, candidate counts or existence of a split polynomial. FrobeniusAffineTraceDescent treats the separate affine companion consistency step. No novelty claim is made for the underlying cyclic norm mechanism.

## References

- Truth anchor: `D5/S3/Factorization/Galois/OddCyclicTwistedProduct.bijective_twisted_product_of_bijective_square`
- Truth anchor: `D5/S3/Factorization/Galois/OddCyclicTwistedProduct.exists_twisted_product_iff`
- Truth anchor: `D5/S3/Factorization/Galois/OddCyclicTwistedProduct.explicit_preimage`
- Truth anchor: `D5/S3/Factorization/Galois/OddCyclicTwistedProduct.twisted_product_eq_one_iff`
