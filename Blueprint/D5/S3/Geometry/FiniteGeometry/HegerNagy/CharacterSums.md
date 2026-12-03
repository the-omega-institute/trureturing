# Characteristic-two character sums

## Abstract

The trace character and the second moment bound the sums needed to find disjoint translated arcs.

**Theorem 1.1 (As zero iff).**

$$\forall x\in F,{\operatorname{asMap}} (x)=0\Leftrightarrow x=0\lor x=1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.as_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Factoring x²+x gives the two elements of the kernel.

**Definition 1.2 (Kloosterman).**

$$\forall A,B\in F,{\operatorname{kloosterman}} (A,B)=\sum_{u\in F,u\neq 0}{\operatorname{sign}} (A\cdot u+B/u)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.kloosterman` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the trace sign with a linear and a reciprocal term over nonzero elements.

**Theorem 1.3 (Neg eq self).**

$$\forall x\in F,-x=x$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.neg_eq_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Additive inversion agrees with the identity in characteristic two.

**Theorem 1.4 (As range iff).**

$$\forall u\in F,u\in {\operatorname{range}} ({\operatorname{asMap}} )\Leftrightarrow {\operatorname{tr}} (u)=0$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.as_range_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace vanishes on the image, which has half the field cardinality.

**Theorem 1.5 (Two pole sum).**

$$\forall k,e\in F,{\operatorname{tr}} (k)=0\Rightarrow \exists A\in F,\sum_{x\in F,x\neq 0,x\neq 1}{\operatorname{sign}} (k\cdot x+e/x+e/(x+1))={\operatorname{kloosterman}} (A,e)+{\operatorname{kloosterman}} (A+1,e)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.two_pole_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a trace-zero linear coefficient, the substitution x ↦ x²+x replaces the two-pole sum by two Kloosterman sums.

**Theorem 1.6 (Sum as fibers).**

$$\forall g\in {\operatorname{maps}} (F,R),\sum_{x\in F}g({\operatorname{asMap}} (x))=\sum_{u\in F,{\operatorname{tr}} (u)=0}(g(u)+g(u))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sum_as_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The map has two preimages at every trace-zero value and none at trace-one values.

**Theorem 1.7 (Pair reciprocals).**

$$\forall e,x\in F,x\neq 0\land x\neq 1\Rightarrow e/x+e/(x+1)=e/{\operatorname{asMap}} (x)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.pair_reciprocals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Away from the poles, the two reciprocal terms combine into a function of x²+x.

**Definition 1.8 (Tr).**

$$\forall x\in F,{\operatorname{tr}} (x)={\operatorname{Trace}} ({\operatorname{GF}} (2),F,x)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the absolute trace to the binary prime field.

**Definition 1.9 (Sign).**

$$\forall x\in F,{\operatorname{sign}} (x)={\operatorname{if}} {\operatorname{tr}} (x)=0{\operatorname{then}} 1{\operatorname{else}} -1$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sign` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The trace character takes value one at trace zero and minus one at trace one.

**Definition 1.10 (As Map).**

$$\forall x\in F,{\operatorname{asMap}} (x)=x^{2}+x$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.asMap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use x ↦ x²+x as an additive map.

**Theorem 1.11 (Tr sq).**

$$\forall x\in F,{\operatorname{tr}} (x^{2})={\operatorname{tr}} (x)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Frobenius automorphism preserves the absolute trace.

**Theorem 1.12 (Tr add).**

$$\forall x,y\in F,{\operatorname{tr}} (x+y)={\operatorname{tr}} (x)+{\operatorname{tr}} (y)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The absolute trace is additive.

**Theorem 1.13 (Sign sq).**

$$\forall x\in F,{\operatorname{sign}} (x^{2})={\operatorname{sign}} (x)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sign_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Squaring the trace argument preserves its sign.

**Theorem 1.14 (Tr surj).**

$$\forall b\in {\operatorname{GF}} (2),\exists x\in F,{\operatorname{tr}} (x)=b$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.tr_surj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite field extension is separable, so the absolute trace is onto.

**Theorem 1.15 (Sign add).**

$$\forall x,y\in F,{\operatorname{sign}} (x+y)={\operatorname{sign}} (x)\cdot {\operatorname{sign}} (y)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.sign_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Addition of trace arguments multiplies the signs.

**Definition 1.16 (Absolute Trace).**

$$\forall x\in F,{\operatorname{absoluteTrace}} (x)={\operatorname{Trace}} ({\operatorname{GF}} (2),F,x)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.absoluteTrace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the trace to express the characteristic-two additive character.

**Theorem 1.17 (Trace Sign apply).**

$$\forall x\in F,{\operatorname{traceSign}} (x)={\operatorname{if}} {\operatorname{absoluteTrace}} (x)=0{\operatorname{then}} 1{\operatorname{else}} -1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.traceSign_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Its value is given by the two possible binary traces.

**Theorem 1.18 (Trace Sign ne one).**

$${\operatorname{traceSign}} \neq 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.traceSign_ne_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Surjectivity of the trace provides an element with character value minus one.

**Definition 1.19 (K).**

$$\forall c\in F,K(c)=\sum_{x\in F^{{\operatorname{units}} }}{\operatorname{traceSign}} (x+c/x)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.K` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum is indexed by the units, with argument x+c/x.

**Theorem 1.20 (K zero).**

$$K(0)=-1$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.K_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Character orthogonality gives total zero on the field. Omitting zero leaves minus one.

**Theorem 1.21 (Abs K le).**

$$\forall c\in F,16\le {\operatorname{card}} (F)\Rightarrow \mid K(c)\mid \le (6/5)\cdot {\operatorname{card}} (F)^{3/4}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/HegerNagy/CharacterSums.abs_K_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A square identity and the exact second moment yield the bound by Cauchy–Schwarz.

**Definition 1.22 (Trace Sign).**

$$\forall x\in F,{\operatorname{traceSign}} (x)={\operatorname{if}} {\operatorname{absoluteTrace}} (x)=0{\operatorname{then}} 1{\operatorname{else}} -1$$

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
