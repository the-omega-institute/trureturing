# Binary finite-field certificates

## Abstract

Polynomial masks encode arithmetic over binary extensions and certify translation data for the finite range.

**Theorem 1.1 (Decode one).**

$$\forall R\in \operatorname{CommRings}, \forall x\in R, \forall n\in \mathbb{N}, 0<n \Rightarrow \operatorname{decode}\left(x, n, 1\right)=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A mask supported at the constant coefficient evaluates to one as soon as that coefficient is included.

**Theorem 1.2 (Decode xor).**

$$\forall R\in \operatorname{CharTwoCommRings}, \forall x\in R, \forall n, a, b\in \mathbb{N}, \operatorname{decode}\left(x, n, \operatorname{xor}\left(a, b\right)\right)=\operatorname{decode}\left(x, n, a\right)+\operatorname{decode}\left(x, n, b\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_xor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exclusive-or of coefficients is addition in characteristic two.

**Definition 1.3 (Reduce Step).**

$$\forall q, f, v\in \mathbb{N}, \operatorname{reduceStep}\left(q, f, v\right)=\operatorname{if} q\le 2\cdot v\operatorname{then} \operatorname{xor}\left(2\cdot v, f\right)\operatorname{else} 2\cdot v$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.reduceStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply a bit mask by the indeterminate and reduce by the modulus if the leading bit reaches its degree.

**Theorem 1.4 (Decode zero).**

$$\forall R\in \operatorname{CommRings}, \forall x\in R, \forall n\in \mathbb{N}, \operatorname{decode}\left(x, n, 0\right)=0$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All coefficients vanish in the zero mask.

**Theorem 1.5 (Decode shift).**

$$\forall R\in \operatorname{CommRings}, \forall x\in R, \forall n, a, k\in \mathbb{N}, \operatorname{decode}\left(x, n+k, \operatorname{shift}\left(a, k\right)\right)=x^{k}\cdot \operatorname{decode}\left(x, n, a\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Shifting the coefficient mask inserts a power of the indeterminate.

**Theorem 1.6 (Mem four Span).**

$$\forall F\in \operatorname{CharTwoFields}, \forall a, b, x\in F, x\in \operatorname{fourSpan}\left(a, b\right) \Leftrightarrow x\in \{0, a, b, a+b\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.mem_fourSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Membership is given by the four listed linear combinations.

**Theorem 1.7 (Card four Span).**

$$\forall F\in \operatorname{CharTwoFields}, \forall a, b\in F, (a\neq 0 \land b\neq 0 \land a\neq b) \Rightarrow \operatorname{natCard}\left(\operatorname{fourSpan}\left(a, b\right)\right)=4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.card_fourSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonzero distinct generators give four different combinations.

**Theorem 1.8 (Decode append).**

$$\forall R\in \operatorname{CommRings}, \forall x\in R, \forall n, a\in \mathbb{N}, \operatorname{decode}\left(x, n+1, a\right)=(\operatorname{if} \operatorname{testBit}\left(a, 0\right)\operatorname{then} 1\operatorname{else} 0)+x\cdot \operatorname{decode}\left(x, n, \operatorname{floor}\left(a/2\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bit test supplies a coefficient in R. The quotient of the mask by two uses natural-number division, with the result rounded down.

**Theorem 1.9 (Decode extend).**

$$\forall R\in \operatorname{CommRings}, \forall x\in R, \forall m, n, a\in \mathbb{N}, (a<2^{m} \land m\le n) \Rightarrow \operatorname{decode}\left(x, n, a\right)=\operatorname{decode}\left(x, m, a\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_extend` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Additional coefficient positions above the mask bound contribute zero.

**Definition 1.10 (Binary Polynomial).**

$$\forall m, f\in \mathbb{N}, \operatorname{binaryPolynomial}\left(m, f\right)=\operatorname{decode}\left(X, m+1, f\right)\in GF\left(2\right)[X]$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.binaryPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Interpret the modulus mask in the polynomial ring over the binary prime field.

**Theorem 1.11 (Irreducible of modulus Check).**

$$\forall m, f\in \mathbb{N}, (2\le m \land \operatorname{logTwo}\left(f\right)=m \land \operatorname{frobeniusX}\left(m, f, m\right)=2 \land (\forall p\in \mathbb{N}, (\operatorname{Prime}\left(p\right) \land p\mid m) \Rightarrow \operatorname{polynomialGcd}\left(m, m+2, f, \operatorname{xor}\left(\operatorname{frobeniusX}\left(m, f, \operatorname{floor}\left(m/p\right)\right), 2\right)\right)=1)) \Rightarrow (\operatorname{Irreducible}\left(\operatorname{binaryPolynomial}\left(m, f\right)\right) \land \operatorname{natDegree}\left(\operatorname{binaryPolynomial}\left(m, f\right)\right)=m)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.irreducible_of_modulusCheck` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The premise expands the private Boolean test under m ≥ 2. Here logTwo is the natural floor of the base-two logarithm. frobeniusX starts at mask 2 and iterates modular squaring using multiply with q = 2^m and fuel m. polynomialGcd(m,n,a,b) starts with fuel n, returns zero at fuel zero, returns a when b is zero at positive fuel, and otherwise recurses on b and the remainder of a by b. Each remainder step XORs a shifted divisor when its candidate leading bit is set, testing shifts from m − logTwo(b) down to zero with natural truncated subtraction in the fuel m + 1 − logTwo(b). The prime-divisor tests use the natural quotient m/p.

**Theorem 1.12 (Finite Translation Certificate).**

$$\forall m\in \mathbb{N}, (5\le m \land m\le 15) \Rightarrow (\exists H, K\in \operatorname{AddSubgroups}\left(GF\left(2^{m}\right)\right), \operatorname{natCard}\left(H\right)=4 \land \operatorname{natCard}\left(K\right)=4 \land (\exists \delta\in GF\left(2^{m}\right), \operatorname{Trace}\left(GF\left(2\right), GF\left(2^{m}\right), \delta\right)=1 \land (\forall h\in H, \forall k\in K, h+k\neq 1 \land \operatorname{Trace}\left(GF\left(2\right), GF\left(2^{m}\right), h/(1+h+k)^{2}\right)=0)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.finiteTranslationCertificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

H and K are additive subgroups of the specified finite field. natCard counts their underlying types. Trace is the field trace to GF(2), and the obstruction vanishes for each pair of elements.

**Definition 1.13 (Trace).**

$$\forall q, f, m, n, a\in \mathbb{N}, \operatorname{trace}\left(q, f, m, 0, a\right)=0 \land \operatorname{trace}\left(q, f, m, n+1, a\right)=\operatorname{xor}\left(a, \operatorname{trace}\left(q, f, m, n, \operatorname{multiply}\left(q, f, m, a, a\right)\right)\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.trace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The parameters q, f, m, n and a are natural numbers. The squaring step uses m as the multiplication fuel and the outer recurrence runs for n steps.

**Definition 1.14 (Decode).**

$$\forall R\in \operatorname{Semirings}, \forall x\in R, \forall n, a\in \mathbb{N}, \operatorname{decode}\left(x, n, a\right)=\sum_{i<n}(\operatorname{if} \operatorname{testBit}\left(a, i\right)\operatorname{then} 1\operatorname{else} 0)\cdot x^{i}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The bit test supplies a coefficient of zero or one in the semiring R. The sum runs over the natural indices below n.

**Definition 1.15 (Four Span).**

$$\forall F\in \operatorname{CharTwoFields}, \forall a, b\in F, \operatorname{fourSpan}\left(a, b\right)\in \operatorname{AddSubgroups}\left(F\right) \land (\forall x\in F, x\in \operatorname{fourSpan}\left(a, b\right) \Leftrightarrow x\in \{0, a, b, a+b\})$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.fourSpan` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is an additive subgroup of a characteristic-two field, with the displayed four candidates as its underlying set.

**Definition 1.16 (Multiply).**

$$\forall q, f, n, a, b\in \mathbb{N}, \operatorname{multiply}\left(q, f, 0, a, b\right)=0 \land (b=0 \Rightarrow \operatorname{multiply}\left(q, f, n+1, a, b\right)=0) \land (b\neq 0 \Rightarrow \operatorname{multiply}\left(q, f, n+1, a, b\right)=(\operatorname{if} \operatorname{testBit}\left(b, 0\right)\operatorname{then} \operatorname{xor}\left(a, \operatorname{multiply}\left(q, f, n, \operatorname{reduceStep}\left(q, f, a\right), \operatorname{floor}\left(b/2\right)\right)\right)\operatorname{else} \operatorname{multiply}\left(q, f, n, \operatorname{reduceStep}\left(q, f, a\right), \operatorname{floor}\left(b/2\right)\right)))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.multiply` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The multiplication recurrence uses natural-number division rounded down in each shift of b.

**Definition 1.17 (Subgroup).**

$$\forall a, b\in \mathbb{N}, \operatorname{subgroup}\left(a, b\right)=[0, a, b, \operatorname{xor}\left(a, b\right)]$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.subgroup` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

List the binary linear span of the two masks.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.binaryPolynomial`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.card_fourSpan`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_append`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_extend`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_one`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_shift`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_xor`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_zero`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.finiteTranslationCertificate`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.fourSpan`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.irreducible_of_modulusCheck`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.mem_fourSpan`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.multiply`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.reduceStep`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.subgroup`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.trace`
