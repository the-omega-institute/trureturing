# Cyclic relative trace-one difference sets

## Abstract

A cyclic exponent equivalence transports the relative trace-one set and identifies its forbidden subgroup by the norm.

**Definition 1.1 (The forbidden step).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \operatorname{step}\left(F, E\right) = \operatorname{NatDiv}\left(\operatorname{NatCard}\left(E\right) - 1, \operatorname{NatCard}\left(F\right) - 1\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.step` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For finite fields E/F with the specified algebra map, put M=(card(E)-1)/(card(F)-1), using natural division. If q=card(F) and m is the relative dimension, then card(E)=q^m.

**Definition 1.2 (One fixed exponent coordinate).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall N: \operatorname{Nat}, \forall e: \operatorname{Multiplicative}\left(\operatorname{ZMod}\left(N\right)\right) \equiv* \operatorname{Units}\left(E\right), \forall i: \operatorname{ZMod}\left(N\right), (i \in \operatorname{cyclicSet}\left(F, E, e\right)) \Leftrightarrow (\operatorname{apply}\left(e, \operatorname{ofAdd}\left(i\right)\right) \in \operatorname{traceOne}\left(F, E\right))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.cyclicSet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let e be a multiplicative equivalence from Multiplicative(ZMod N) to E multiplicative units. Define R in ZMod N by requiring the relative trace of e(i) to equal one. The upstream cyclic-group equivalence can be chosen from a generator of the finite-field unit group, with N=card(E)-1. All statements use this same e and R.

**Definition 1.3 (Ordered cyclic differences).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall N: \operatorname{Nat}, \forall e: \operatorname{Multiplicative}\left(\operatorname{ZMod}\left(N\right)\right) \equiv* \operatorname{Units}\left(E\right), \forall s: \operatorname{ZMod}\left(N\right), \operatorname{differenceFiber}\left(F, E, e, s\right) = \operatorname{Subtype}\left((p: \operatorname{ZMod}\left(N\right) \times \operatorname{ZMod}\left(N\right)) \mapsto ((p).1 \in \operatorname{cyclicSet}\left(F, E, e\right)) \land (((p).2 \in \operatorname{cyclicSet}\left(F, E, e\right)) \land ((p).1 - (p).2 = s))\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.differenceFiber` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For s in ZMod N the fibre consists of ordered pairs (i,j) in R x R with i-j=s. The exponent equivalence sends this difference to e(i)/e(j), preserving the order of both coordinates.

**Theorem 1.4 (The actual forbidden subgroup).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall N: \operatorname{Nat}, \forall e: \operatorname{Multiplicative}\left(\operatorname{ZMod}\left(N\right)\right) \equiv* \operatorname{Units}\left(E\right), \forall i: \operatorname{ZMod}\left(N\right), (\operatorname{val}\left(\operatorname{apply}\left(e, \operatorname{ofAdd}\left(i\right)\right)\right) \in \operatorname{range}\left(\operatorname{algebraMap}\left(F, E\right)\right)) \Leftrightarrow (\exists j: \operatorname{ZMod}\left(N\right), \operatorname{cast}\left(\operatorname{step}\left(F, E\right), \operatorname{ZMod}\left(N\right)\right) \cdot j = i)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.forbidden_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every i in ZMod N, e(i) lies in the embedded base field if and only if i=M*j for some j in ZMod N. The finite-field norm satisfies algebraMap(norm(y))=y^M and is surjective on units. Thus the embedded base units are exactly the M-th powers of extension units. Transporting powers through e gives precisely the stated multiples, rather than merely comparing subgroup cardinalities.

**Theorem 1.5 (Every cyclic difference multiplicity).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall N: \operatorname{Nat}, \forall e: \operatorname{Multiplicative}\left(\operatorname{ZMod}\left(N\right)\right) \equiv* \operatorname{Units}\left(E\right), \forall s: \operatorname{ZMod}\left(N\right), ((s = 0) \Rightarrow (\operatorname{NatCard}\left(\operatorname{differenceFiber}\left(F, E, e, s\right)\right) = \operatorname{NatCard}\left(F\right)^{\operatorname{finrank}\left(F, E\right) - 1})) \land ((((\neg (s = 0)) \land (\exists j: \operatorname{ZMod}\left(N\right), \operatorname{cast}\left(\operatorname{step}\left(F, E\right), \operatorname{ZMod}\left(N\right)\right) \cdot j = s)) \Rightarrow (\operatorname{NatCard}\left(\operatorname{differenceFiber}\left(F, E, e, s\right)\right) = 0)) \land ((\neg (\exists j: \operatorname{ZMod}\left(N\right), \operatorname{cast}\left(\operatorname{step}\left(F, E\right), \operatorname{ZMod}\left(N\right)\right) \cdot j = s)) \Rightarrow (\operatorname{NatCard}\left(\operatorname{differenceFiber}\left(F, E, e, s\right)\right) = \operatorname{NatCard}\left(F\right)^{\operatorname{finrank}\left(F, E\right) - 2})))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.card_differenceFiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write q=card(F) and m=dim_F(E). The ordered difference count in the same R is q^(m-1) at s=0, zero at every nonzero multiple of M, and q^(m-2) elsewhere. This follows from an equivalence of the ordered difference fibre with the relative trace-one ratio fibre. There is no restriction on characteristic and no lower bound on m. For m=1 the off-base branch is empty; the usual nondegenerate relative difference-set terminology applies when m>=2.

**Theorem 1.6 (Reduction separates trace-one exponents).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall N: \operatorname{Nat}, \forall e: \operatorname{Multiplicative}\left(\operatorname{ZMod}\left(N\right)\right) \equiv* \operatorname{Units}\left(E\right), \forall M: \operatorname{Nat}, (\operatorname{step}\left(F, E\right) = M) \Rightarrow (\operatorname{InjOn}\left(\operatorname{reduce}\left(N, M\right), \operatorname{cyclicSet}\left(F, E, e\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.reduction_injOn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a divisor M of N equal to the norm step, reduction from ZMod N to ZMod M is injective on R. Its kernel is exactly the multiples of M: this follows by lifting an element to an integer and applying the integer divisibility criterion for zero in ZMod M. Two distinct members of R with the same reduction would therefore produce a nonzero forbidden difference, contradicting its zero multiplicity.

**Theorem 1.7 (The forbidden step divides the exponent modulus).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall N: \operatorname{Nat}, \forall e: \operatorname{Multiplicative}\left(\operatorname{ZMod}\left(N\right)\right) \equiv* \operatorname{Units}\left(E\right), \operatorname{step}\left(F, E\right) \mid N$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.step_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The norm on units is surjective, so card(F)-1 divides card(E)-1. The given cyclic equivalence identifies N with card(E)-1. Natural division therefore gives M dividing N.

**Definition 1.8 (Both quotient coordinates of one difference).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall N: \operatorname{Nat}, \forall e: \operatorname{Multiplicative}\left(\operatorname{ZMod}\left(N\right)\right) \equiv* \operatorname{Units}\left(E\right), \forall A: \operatorname{Type}, \forall B: \operatorname{Type}, [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{AddCommGroup}\left(B\right)], \forall c: \operatorname{AddEquiv}\left(\operatorname{ZMod}\left(N\right), A \times B\right), \forall s: A, \forall t: B, \operatorname{jointFiber}\left(F, E, e, c, s, t\right) = \operatorname{Subtype}\left((p: \operatorname{ZMod}\left(N\right) \times \operatorname{ZMod}\left(N\right)) \mapsto ((p).1 \in \operatorname{cyclicSet}\left(F, E, e\right)) \land (((p).2 \in \operatorname{cyclicSet}\left(F, E, e\right)) \land (\operatorname{apply}\left(c, (p).1 - (p).2\right) = (s, t)))\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.jointFiber` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given an additive equivalence c from ZMod N to A x B, jointFiber(s,t) consists of ordered pairs in R whose difference maps to (s,t).

**Definition 1.9 (The first quotient coordinate).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall N: \operatorname{Nat}, \forall e: \operatorname{Multiplicative}\left(\operatorname{ZMod}\left(N\right)\right) \equiv* \operatorname{Units}\left(E\right), \forall A: \operatorname{Type}, \forall B: \operatorname{Type}, [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{AddCommGroup}\left(B\right)], \forall c: \operatorname{AddEquiv}\left(\operatorname{ZMod}\left(N\right), A \times B\right), \forall s: A, \operatorname{projectionFiber}\left(F, E, e, c, s\right) = \operatorname{Subtype}\left((p: \operatorname{ZMod}\left(N\right) \times \operatorname{ZMod}\left(N\right)) \mapsto ((p).1 \in \operatorname{cyclicSet}\left(F, E, e\right)) \land (((p).2 \in \operatorname{cyclicSet}\left(F, E, e\right)) \land ((\operatorname{apply}\left(c, (p).1 - (p).2\right)).1 = s))\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.projectionFiber` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For the same equivalence c, projectionFiber(s) consists of ordered pairs in R for which the first coordinate of c(i-j) equals s.

**Theorem 1.10 (Joint coordinates have a unique cyclic lift).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall N: \operatorname{Nat}, \forall e: \operatorname{Multiplicative}\left(\operatorname{ZMod}\left(N\right)\right) \equiv* \operatorname{Units}\left(E\right), \forall A: \operatorname{Type}, \forall B: \operatorname{Type}, [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{AddCommGroup}\left(B\right)], \forall c: \operatorname{AddEquiv}\left(\operatorname{ZMod}\left(N\right), A \times B\right), \forall s: A, \forall t: B, \operatorname{NatCard}\left(\operatorname{jointFiber}\left(F, E, e, c, s, t\right)\right) = \operatorname{NatCard}\left(\operatorname{differenceFiber}\left(F, E, e, \operatorname{apply}\left(\operatorname{symm}\left(c\right), (s, t)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.card_jointFiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The joint fibre at (s,t) has exactly the original difference count at c inverse applied to (s,t). This retains both coordinates of the same ordered pair and uses injectivity of c. This identity does not require E to be finite.

**Theorem 1.11 (Forgetting the second coordinate).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall N: \operatorname{Nat}, \forall e: \operatorname{Multiplicative}\left(\operatorname{ZMod}\left(N\right)\right) \equiv* \operatorname{Units}\left(E\right), \forall A: \operatorname{Type}, \forall B: \operatorname{Type}, [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{AddCommGroup}\left(B\right)], \forall c: \operatorname{AddEquiv}\left(\operatorname{ZMod}\left(N\right), A \times B\right), \forall s: A, (\forall t: B, \neg (\exists j: \operatorname{ZMod}\left(N\right), \operatorname{cast}\left(\operatorname{step}\left(F, E\right), \operatorname{ZMod}\left(N\right)\right) \cdot j = \operatorname{apply}\left(\operatorname{symm}\left(c\right), (s, t)\right))) \Rightarrow (\operatorname{NatCard}\left(\operatorname{projectionFiber}\left(F, E, e, c, s\right)\right) = \operatorname{NatCard}\left(B\right) \cdot \operatorname{NatCard}\left(F\right)^{\operatorname{finrank}\left(F, E\right) - 2})$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.card_projectionFiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume every lift c inverse of (s,t), for every t in B, lies outside the subgroup of M-multiples. The number of ordered pairs with first difference coordinate s is then card(B)*q^(m-2). Finiteness of E makes its unit group finite; the exponent equivalence e therefore makes ZMod N finite. The injection b mapped to c inverse of (0,b) then makes B finite, so finiteness of B is derived. An equivalence partitions this fibre by the actual second difference coordinate, and each joint fibre has the same off-base multiplicity. Separate attainability claims are never combined as though they came from one pair.

The generic cardinalities follow without companion bindings. The restriction of i mapped to e(ofAdd(i)) identifies R with the trace-one units, which identify with ratioFiber(1) by x mapped to (x,x). Thus card(R)=q^(m-1). For the forbidden subgroup, let u be Units.map(algebraMap F E). Its injectivity follows from that of the algebra map. A unit g belongs to its image exactly when its value belongs to the base-field image: a nonzero base preimage c is sent back to Units.mk0(c). The same exponent equivalence, restricted using forbidden_iff, identifies the M-multiples with range(u). MonoidHom.ofInjective and Nat.card_units then give card(F)-1. These arguments apply to every extension and every supplied e, including degree one. Natural division in step is exact because the onto norm implies card(F)-1 divides card(E)-1.

Lukas Kölsch, arXiv:2612.07668v1, Section 2.2, Theorem 7 and equation (2), states the classical counts with Q=q and K=q^(m-1); Lemma 8 gives reduction injectivity. These source statements are known mathematics. The formulas here use the specified algebra map and one cyclic equivalence, with no assumed subgroup identification. The joint quotient formulas are repo-derived consequences of the same ordered differences. Source: https://arxiv.org/html/2612.07668v1

For the concrete application take F=GaloisField 2 4 and E=FiniteField.Extension F 2 2 with its supplied algebra structure. The existing Extension cardinality and dimension theorems give q=16, m=2, card(E)=256, N=255 and M=17. Choose one generator of E units and its exponent equivalence e; R is the same trace-one set throughout. It has 16 elements, its forbidden subgroup has 15 elements, and its ordered differences have multiplicities 16, 0 and 1 in the three cases. The relative trace of one is zero because the characteristic is two and the relative degree is two; surjectivity still follows from separability.

Let rho, pi and theta be reduction from ZMod 255 to ZMod 17, ZMod 85 and ZMod 3 respectively, and let alpha reduce ZMod 85 to ZMod 17. Then rho=alpha composed with pi. Reduction rho is injective on R, hence pi is also injective there. The Chinese remainder equivalence identifies ZMod 255 with ZMod 85 x ZMod 3 by the joint map (pi,theta). For s in ZMod 85 with alpha(s) nonzero, every joint lift of (s,t) lies off the forbidden subgroup. Each prescribed joint difference (s,t) has exactly one ordered R-pair, and prescribing only s gives exactly three. Theta does not factor through pi on the full cyclic group: 0 and 85 have the same pi-image and different theta-images. These conclusions supply this relative difference interface and do not construct a set of order 765 or resolve a multiplier conjecture.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.card_differenceFiber`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.card_jointFiber`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.card_projectionFiber`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.cyclicSet`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.differenceFiber`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.forbidden_iff`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.jointFiber`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.projectionFiber`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.reduction_injOn`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.step`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.step_dvd`
- Dependency: [D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet](TraceOneRelativeDifferenceSet.md)
