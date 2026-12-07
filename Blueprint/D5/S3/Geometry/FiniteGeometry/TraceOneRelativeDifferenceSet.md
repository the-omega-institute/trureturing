# Relative trace-one sets

## Abstract

Relative trace-one sets have exact affine fibre and ordered ratio counts over every finite field extension.

**Definition 1.1 (The joint trace map).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall a: E, \forall y: E, \operatorname{jointTrace}\left(F, E, a, y\right) = (\operatorname{trace}\left(F, E, y\right), \operatorname{trace}\left(F, E, a \cdot y\right))$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.jointTrace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let F and E be finite fields with a specified F-algebra structure on E. Write T for the relative trace from E to F, q for the cardinality of F, and m for the F-dimension of E. For a in E, jointTrace(a) sends y to the ordered pair (T(y), T(a*y)). This is an F-linear map to F x F.

**Definition 1.2 (The same trace-one unit set).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall x: \operatorname{Units}\left(E\right), (x \in \operatorname{traceOne}\left(F, E\right)) \Leftrightarrow (\operatorname{trace}\left(F, E, \operatorname{val}\left(x\right)\right) = 1)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.traceOne` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The set R consists of units x of E for which T(x)=1. Its ambient group is E multiplicative units. A field element with trace one is nonzero, so the unit condition removes no trace-one element.

**Definition 1.3 (Ordered ratios).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall g: \operatorname{Units}\left(E\right), \operatorname{ratioFiber}\left(F, E, g\right) = \operatorname{Subtype}\left((p: \operatorname{Units}\left(E\right) \times \operatorname{Units}\left(E\right)) \mapsto ((p).1 \in \operatorname{traceOne}\left(F, E\right)) \land (((p).2 \in \operatorname{traceOne}\left(F, E\right)) \land (\frac{(p).1}{(p).2} = g))\right)$$

*Formalization.* `D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.ratioFiber` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For g in E multiplicative units, ratioFiber(g) consists of ordered pairs (x,y) of units such that x and y both belong to R and x/y=g. The order of the pair and the orientation x/y are fixed.

**Theorem 1.4 (Independent relative trace forms).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall a: E, (\neg (a \in \operatorname{range}\left(\operatorname{algebraMap}\left(F, E\right)\right))) \Rightarrow (\operatorname{Surjective}\left(\operatorname{jointTrace}\left(F, E, a\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.jointTrace_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every a outside the image of the specified algebra map F to E, jointTrace(a) is surjective. Finite fields are perfect, so the trace pairing is nondegenerate. Choose t with T(t)=1 using trace surjectivity. If y mapped to T(a*y) vanished on ker(T), then applying it to y-T(y)*t would give T(a*y)=T(y)*T(a*t) for every y. Nondegeneracy would force a to be the image of T(a*t), a contradiction. Thus there is v with T(v)=0 and T(a*v) nonzero. The element u*t + ((w-u*T(a*t))/T(a*v))*v maps to every prescribed (u,w).

**Theorem 1.5 (Every affine joint fibre).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall a: E, \forall u: F, \forall v: F, (\forall c: F, (\operatorname{algebraMap}\left(F, E, c\right) = a) \Rightarrow (((v = c \cdot u) \Rightarrow (\operatorname{NatCard}\left(\operatorname{Subtype}\left((y: E) \mapsto \operatorname{jointTrace}\left(F, E, a, y\right) = (u, v)\right)\right) = \operatorname{NatCard}\left(F\right)^{\operatorname{finrank}\left(F, E\right) - 1})) \land ((\neg (v = c \cdot u)) \Rightarrow (\operatorname{NatCard}\left(\operatorname{Subtype}\left((y: E) \mapsto \operatorname{jointTrace}\left(F, E, a, y\right) = (u, v)\right)\right) = 0)))) \land ((\neg (a \in \operatorname{range}\left(\operatorname{algebraMap}\left(F, E\right)\right))) \Rightarrow (\operatorname{NatCard}\left(\operatorname{Subtype}\left((y: E) \mapsto \operatorname{jointTrace}\left(F, E, a, y\right) = (u, v)\right)\right) = \operatorname{NatCard}\left(F\right)^{\operatorname{finrank}\left(F, E\right) - 2}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.card_jointTrace_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every a in E and every u,v in F, the number of y in E with T(y)=u and T(a*y)=v is q^(m-2) if a is outside the base-field image. If a is the image of c in F, the count is q^(m-1) when v=c*u and zero otherwise. The scalar c is unique because the algebra map is injective. These fibres are in E, including zero: imposing units at target (0,0) would change the count. For a surjective linear map, the existing affine-fibre equivalence identifies every fibre with its kernel. Rank-nullity and finite vector-space cardinality give the exponents m-1 and m-2.

**Theorem 1.6 (All ordered ratio multiplicities).**

$$\forall F: \operatorname{Type}, \forall E: \operatorname{Type}, [\operatorname{Field}\left(F\right)] [\operatorname{Field}\left(E\right)] [\operatorname{Finite}\left(E\right)] [\operatorname{Algebra}\left(F, E\right)], \forall g: \operatorname{Units}\left(E\right), ((g = 1) \Rightarrow (\operatorname{NatCard}\left(\operatorname{ratioFiber}\left(F, E, g\right)\right) = \operatorname{NatCard}\left(F\right)^{\operatorname{finrank}\left(F, E\right) - 1})) \land ((((\neg (g = 1)) \land (\operatorname{val}\left(g\right) \in \operatorname{range}\left(\operatorname{algebraMap}\left(F, E\right)\right))) \Rightarrow (\operatorname{NatCard}\left(\operatorname{ratioFiber}\left(F, E, g\right)\right) = 0)) \land ((\neg (\operatorname{val}\left(g\right) \in \operatorname{range}\left(\operatorname{algebraMap}\left(F, E\right)\right))) \Rightarrow (\operatorname{NatCard}\left(\operatorname{ratioFiber}\left(F, E, g\right)\right) = \operatorname{NatCard}\left(F\right)^{\operatorname{finrank}\left(F, E\right) - 2})))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.card_ratioFiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every unit g of E, the ordered ratio count is q^(m-1) at g=1, zero at a nonidentity g in the embedded base field, and q^(m-2) outside that field. The equivalence sends a pair (x,y) with x/y=g to y in the joint fibre at (1,1), and sends y back to (g*y,y). Every statement includes characteristic dividing m; no argument uses T(1) nonzero. There is no lower bound m>=2 in these statements. When m=1 the trace is the identity under the algebra equivalence, R is the singleton consisting of one, and the off-base case is empty. For m>=2 these are the classical relative difference-set parameters with forbidden group F multiplicative units; no novelty claim is made.

The cardinality of R is q^(m-1): the diagonal map x to (x,x) identifies R with ratioFiber(1), whose count is the identity case of card_ratioFiber. Finiteness of F is derived from finiteness of E using the injective algebra map. The remaining field and algebra structures specify the trace and its scalar field; finite fields supply finite dimension and separability. No separate rank, trace-of-one, or positive-degree hypothesis is assumed. Subtraction in the natural exponents is truncated natural subtraction.

Lukas Kölsch, A new family of abelian difference sets disproving the multiplier conjecture, arXiv:2612.07668v1, Section 2.2, Theorem 7 and equation (2), recalls the classical relative difference set with q=Q, m the relative degree and K=q^(m-1). The present repo-derived proofs construct the joint trace witnesses and the actual ordered-pair equivalence from pinned Mathlib trace and fibre APIs. This is a formalization of known mathematics, with the complete affine classification and degree-one boundary explicit. The classical sources cited there are provenance references, without an independent source verification claim here. Source: https://arxiv.org/html/2612.07668v1

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.card_jointTrace_fiber`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.card_ratioFiber`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.jointTrace`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.jointTrace_surjective`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.ratioFiber`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.traceOne`
