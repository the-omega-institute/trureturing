# Binary finite-field certificates

## Abstract

Polynomial masks encode arithmetic over binary extensions and certify translation data for the finite range.

**Theorem 1.1 (Decode one).**

$$\forall n\in N,0<n\Rightarrow {\operatorname{decode}} (x,n,1)=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A mask supported at the constant coefficient evaluates to one as soon as that coefficient is included.

**Theorem 1.2 (Decode xor).**

$$\forall n,a,b\in N,{\operatorname{decode}} (x,n,{\operatorname{xor}} (a,b))={\operatorname{decode}} (x,n,a)+{\operatorname{decode}} (x,n,b)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_xor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exclusive-or of coefficients is addition in characteristic two.

**Definition 1.3 (Reduce Step).**

$$\forall q,f,v\in N,{\operatorname{reduceStep}} (q,f,v)={\operatorname{if}} q\le 2v{\operatorname{then}} {\operatorname{xor}} (2v,f){\operatorname{else}} 2v$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.reduceStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply a bit mask by the indeterminate and reduce by the modulus if the leading bit reaches its degree.

**Theorem 1.4 (Decode zero).**

$$\forall n\in N,{\operatorname{decode}} (x,n,0)=0$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All coefficients vanish in the zero mask.

**Theorem 1.5 (Decode shift).**

$$\forall n,a,k\in N,{\operatorname{decode}} (x,n+k,{\operatorname{shift}} (a,k))=x^{k}\cdot {\operatorname{decode}} (x,n,a)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Shifting the coefficient mask inserts a power of the indeterminate.

**Theorem 1.6 (Mem four Span).**

$$\forall a,b,x\in F,x\in {\operatorname{fourSpan}} (a,b)\Leftrightarrow x\in [0,a,b,a+b]$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.mem_fourSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Membership is given by the four listed linear combinations.

**Theorem 1.7 (Card four Span).**

$$\forall a,b\in F,a\neq 0\land b\neq 0\land a\neq b\Rightarrow {\operatorname{card}} ({\operatorname{fourSpan}} (a,b))=4$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.card_fourSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonzero distinct generators give four different combinations.

**Theorem 1.8 (Decode append).**

$$\forall n,a\in N,{\operatorname{decode}} (x,n+1,a)={\operatorname{bit}} (a,0)+x\cdot {\operatorname{decode}} (x,n,{\operatorname{floor}} (a/2))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bottom bit gives the constant term and the remaining bits give the quotient by the indeterminate.

**Theorem 1.9 (Decode extend).**

$$\forall m,n,a\in N,a<2^{m}\land m\le n\Rightarrow {\operatorname{decode}} (x,n,a)={\operatorname{decode}} (x,m,a)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode_extend` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Additional coefficient positions above the mask bound contribute zero.

**Definition 1.10 (Binary Polynomial).**

$$\forall m,f\in N,{\operatorname{binaryPolynomial}} (m,f)={\operatorname{decode}} (X,m+1,f)\in {\operatorname{GF}} (2)[X]$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.binaryPolynomial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Interpret the modulus mask in the polynomial ring over the binary prime field.

**Theorem 1.11 (Irreducible of modulus Check).**

$$\forall m,f\in N,2\le m\land {\operatorname{modulusCheck}} (m,f)={\operatorname{True}} \Rightarrow {\operatorname{Irreducible}} ({\operatorname{binaryPolynomial}} (m,f))\land {\operatorname{degree}} ({\operatorname{binaryPolynomial}} (m,f))=m$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.irreducible_of_modulusCheck` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Frobenius and polynomial gcd conditions exclude every proper irreducible factor.

**Theorem 1.12 (Finite Translation Certificate).**

$$\forall m\in N,5\le m\land m\le 15\Rightarrow \exists H,K\le {\operatorname{GF}} (2^{m}),{\operatorname{card}} (H)=4\land {\operatorname{card}} (K)=4\land \exists \delta \in {\operatorname{GF}} (2^{m}),{\operatorname{tr}} (\delta )=1\land (\forall h\in H,\forall k\in K,h+k\neq 1\land {\operatorname{tr}} (h/(1+h+k)^{2})=0)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.finiteTranslationCertificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Decode each pair of spans in its certified field and transport the witnesses to the corresponding Galois field. Each of the sixteen pairs has nonzero denominator and the required trace.

**Definition 1.13 (Trace).**

$$\forall q,f,m,n,a\in N,{\operatorname{trace}} (q,f,m,0,a)=0\land {\operatorname{trace}} (q,f,m,n+1,a)={\operatorname{xor}} (a,{\operatorname{trace}} (q,f,m,n,{\operatorname{multiply}} (q,f,m,a,a)))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.trace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the iterated binary Frobenius powers by exclusive-or.

**Definition 1.14 (Decode).**

$$\forall x\in R,\forall n,a\in N,{\operatorname{decode}} (x,n,a)=\sum_{i<n}{\operatorname{bit}} (a,i)\cdot x^{i}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.decode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Evaluate the coefficients indicated by the first n bits at the given element.

**Definition 1.15 (Four Span).**

$$\forall a,b\in F,{\operatorname{fourSpan}} (a,b)=\{0,a,b,a+b\}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.fourSpan` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The zero element, the two generators and their sum form an additive subgroup in characteristic two.

**Definition 1.16 (Multiply).**

$$\forall q,f,n,a,b\in N,{\operatorname{multiply}} (q,f,0,a,b)=0\land (b=0\Rightarrow {\operatorname{multiply}} (q,f,n+1,a,b)=0)\land (b\neq 0\Rightarrow {\operatorname{multiply}} (q,f,n+1,a,b)={\operatorname{if}} {\operatorname{bit}} (b,0)=1{\operatorname{then}} {\operatorname{xor}} (a,{\operatorname{multiply}} (q,f,n,{\operatorname{reduceStep}} (q,f,a),{\operatorname{floor}} (b/2))){\operatorname{else}} {\operatorname{multiply}} (q,f,n,{\operatorname{reduceStep}} (q,f,a),{\operatorname{floor}} (b/2)))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/BinaryCertificates.multiply` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The recursion computes polynomial multiplication by shifting, reducing and adding selected terms.

**Definition 1.17 (Subgroup).**

$$\forall a,b\in N,{\operatorname{subgroup}} (a,b)=[0,a,b,{\operatorname{xor}} (a,b)]$$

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
