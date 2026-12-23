# Characteristic-two character sums

## Abstract

The trace character and the second moment bound the sums needed to find disjoint translated arcs.

**Theorem 1.1 (As zero iff).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall x\in F, \operatorname{asMap}\left(x\right)=0 \Leftrightarrow (x=0 \lor x=1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.as_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Factoring x²+x gives the two elements of the kernel.

**Definition 1.2 (Kloosterman).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall A, B\in F, \operatorname{kloosterman}\left(A, B\right)=\sum_{u\in F, u\neq 0}\operatorname{sign}\left(A\cdot u+B/u\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.kloosterman` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the trace sign with a linear and a reciprocal term over nonzero elements.

**Theorem 1.3 (Neg eq self).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall x\in F, -x=x$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.neg_eq_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the characteristic-two negation identity in Mathlib, used here in a finite field.

**Theorem 1.4 (As range iff).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall u\in F, u\in \operatorname{range}\left(\operatorname{asMap}\right) \Leftrightarrow \operatorname{tr}\left(u\right)=0$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.as_range_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace vanishes on the image, which has half the field cardinality.

**Theorem 1.5 (Two pole sum).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall k, e\in F, \operatorname{tr}\left(k\right)=0 \Rightarrow (\exists A\in F, \sum_{x\in F, x\neq 0, x\neq 1}\operatorname{sign}\left(k\cdot x+e/x+e/(x+1)\right)=\operatorname{kloosterman}\left(A, e\right)+\operatorname{kloosterman}\left(A+1, e\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.two_pole_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a trace-zero linear coefficient, the substitution x ↦ x²+x replaces the two-pole sum by two Kloosterman sums.

**Theorem 1.6 (Sum as fibers).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall R\in \operatorname{AddCommMonoids}, \forall g\in \operatorname{Maps}\left(F, R\right), \sum_{x\in F}g\left(\operatorname{asMap}\left(x\right)\right)=\sum_{u\in F, \operatorname{tr}\left(u\right)=0}(g\left(u\right)+g\left(u\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sum_as_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map has two preimages at every trace-zero value and none at trace-one values.

**Theorem 1.7 (Pair reciprocals).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall e, x\in F, (x\neq 0 \land x\neq 1) \Rightarrow e/x+e/(x+1)=e/\operatorname{asMap}\left(x\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.pair_reciprocals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Away from the poles, the two reciprocal terms combine into a function of x²+x.

**Definition 1.8 (Tr).**

$$\forall F\in \operatorname{CharTwoFields}, \forall x\in F, \operatorname{tr}\left(x\right)=\operatorname{Trace}\left(GF\left(2\right), F, x\right)\in GF\left(2\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the absolute trace to the binary prime field.

**Definition 1.9 (Sign).**

$$\forall F\in \operatorname{CharTwoFields}, \forall x\in F, \operatorname{sign}\left(x\right)=(\operatorname{if} \operatorname{tr}\left(x\right)=0\operatorname{then} 1\operatorname{else} -1)\in \mathbb{Z}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The trace character takes value one at trace zero and minus one at trace one.

**Definition 1.10 (As Map).**

$$\forall F\in \operatorname{CharTwoFields}, \operatorname{asMap}\in \operatorname{AddHom}\left(F, F\right) \land (\forall x\in F, \operatorname{asMap}\left(x\right)=x^{2}+x)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.asMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use x ↦ x²+x as an additive map.

**Theorem 1.11 (Tr sq).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall x\in F, \operatorname{tr}\left(x^{2}\right)=\operatorname{tr}\left(x\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Frobenius automorphism preserves the absolute trace.

**Theorem 1.12 (Tr add).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall x, y\in F, \operatorname{tr}\left(x+y\right)=\operatorname{tr}\left(x\right)+\operatorname{tr}\left(y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The absolute trace is additive.

**Theorem 1.13 (Sign sq).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall x\in F, \operatorname{sign}\left(x^{2}\right)=\operatorname{sign}\left(x\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sign_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Squaring the trace argument preserves its sign.

**Theorem 1.14 (Tr surj).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall b\in GF\left(2\right), \exists x\in F, \operatorname{tr}\left(x\right)=b$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr_surj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite field extension is separable, so the absolute trace is onto.

**Theorem 1.15 (Sign add).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall x, y\in F, \operatorname{sign}\left(x+y\right)=\operatorname{sign}\left(x\right)\cdot \operatorname{sign}\left(y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sign_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Addition of trace arguments multiplies the signs.

**Definition 1.16 (Absolute Trace).**

$$\forall F\in \operatorname{CharTwoFields}, \operatorname{absoluteTrace}\in \operatorname{LinearMaps}\left(GF\left(2\right), F, GF\left(2\right)\right) \land (\forall x\in F, \operatorname{absoluteTrace}\left(x\right)=\operatorname{Trace}\left(GF\left(2\right), F, x\right))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.absoluteTrace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the trace to express the characteristic-two additive character.

**Theorem 1.17 (Trace Sign apply).**

$$\forall F\in \operatorname{CharTwoFields}, \forall x\in F, \operatorname{traceSign}\left(x\right)=\operatorname{if} \operatorname{absoluteTrace}\left(x\right)=0\operatorname{then} 1\operatorname{else} -1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.traceSign_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Its value is given by the two possible binary traces.

**Theorem 1.18 (Trace Sign ne one).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \operatorname{traceSign}\neq 1\in \operatorname{AddChar}\left(F, \mathbb{R}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.traceSign_ne_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The unit character has real value one everywhere. Surjectivity of the trace gives an element with character value minus one.

**Definition 1.19 (K).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall c\in F, K\left(c\right)=\sum_{x\in \operatorname{Units}\left(F\right)}\operatorname{traceSign}\left(\operatorname{coe}\left(x, F\right)+c/\operatorname{coe}\left(x, F\right)\right)\in \mathbb{R}$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.K` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum is indexed by the units, with argument x+c/x.

**Theorem 1.20 (K zero).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, K\left(0\right)=-1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.K_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Character orthogonality gives total zero on the field. Omitting zero leaves minus one.

**Theorem 1.21 (Abs K le).**

$$\forall F\in \operatorname{FiniteCharTwoFields}, \forall c\in F, 16\le \operatorname{fintypeCard}\left(F\right) \Rightarrow \operatorname{abs}\left(K\left(c\right)\right)\le \frac{6}{5}\cdot \operatorname{coe}\left(\operatorname{fintypeCard}\left(F\right), \mathbb{R}\right)^{\frac{3}{4}}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.abs_K_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The size hypothesis is in the naturals. The bound takes the absolute value in the reals, casts the field cardinality to the reals, and uses real division and real exponentiation.

**Definition 1.22 (Trace Sign).**

$$\forall F\in \operatorname{CharTwoFields}, \operatorname{traceSign}\in \operatorname{AddChar}\left(F, \mathbb{R}\right) \land (\forall x\in F, \operatorname{traceSign}\left(x\right)=(\operatorname{if} \operatorname{absoluteTrace}\left(x\right)=0\operatorname{then} 1\operatorname{else} -1))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.traceSign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The binary trace determines a real-valued additive character.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.K`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.K_zero`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.abs_K_le`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.absoluteTrace`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.asMap`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.as_range_iff`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.as_zero_iff`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.kloosterman`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.neg_eq_self`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.pair_reciprocals`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sign`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sign_add`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sign_sq`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sum_as_fibers`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr_add`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr_sq`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr_surj`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.traceSign`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.traceSign_apply`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.traceSign_ne_one`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.two_pole_sum`
