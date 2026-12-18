# The Bare Chair Block Quotient

## Abstract

Integer block quotients of the corner-deleted box and their exact fiber cardinalities.

Write P for the integer triples. The predicate cell(s,p) keeps the integer points of the side-2s box outside its upper corner of side s.

**Definition 1.1 (Coordinatewise integer division).**

$$\forall (h : \mathbb{N}), \forall (p : P), \operatorname{blockQuotient}\left(h, p\right) = (\operatorname{ediv}\left(p_{1}, h\right), \operatorname{ediv}\left(p_{2}, h\right), \operatorname{ediv}\left(p_{3}, h\right))$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/BareChairQuotient.blockQuotient` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Divide each coordinate by the natural block width using Euclidean integer division.

**Theorem 1.2 (The preimage of the unit chair).**

$$\forall (h : \mathbb{N}), \forall (p : P), 0 < h \Rightarrow (\operatorname{cell}\left(h, p\right) \Leftrightarrow \operatorname{cell}\left(1, \operatorname{blockQuotient}\left(h, p\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/BareChairQuotient.blockQuotient_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive width, a coordinate lies in the side-2h interval precisely when its quotient is zero or one. It lies in the upper half precisely when its quotient is one, so the corner condition is transported in both directions.

**Theorem 1.3 (Equal-sized retained fibers).**

$$\forall (h : \mathbb{N}), \forall (q : P), (0 < h \land \operatorname{cell}\left(1, q\right)) \Rightarrow \operatorname{card}\left(\{p : P \mid \operatorname{cell}\left(h, p\right) \land \operatorname{blockQuotient}\left(h, p\right) = q\}\right) = h^{3}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/BareChairQuotient.blockQuotient_fiber_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a quotient in the unit chair. The Euclidean remainders can range independently over the three intervals from zero to h exclusive. Recombining the fixed quotient and the remainders gives each fine cell once.

**Theorem 1.4 (Total cardinality and exact image).**

$$\forall (h : \mathbb{N}), 0 < h \Rightarrow (\operatorname{card}\left(\{p : P \mid \operatorname{cell}\left(h, p\right)\}\right) = 7 \times h^{3} \land (\forall (q : P), \operatorname{cell}\left(1, q\right) \Leftrightarrow (\exists (p : P), \operatorname{cell}\left(h, p\right) \land \operatorname{blockQuotient}\left(h, p\right) = q)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/BareChairQuotient.blockQuotient_recovery` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The seven choices of coarse cell and the three remainders give the full chair. Each retained coarse cell has a nonempty fiber, and no other quotient occurs.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChairQuotient.blockQuotient`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChairQuotient.blockQuotient_fiber_card`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChairQuotient.blockQuotient_mem`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChairQuotient.blockQuotient_recovery`
- Dependency: [D5/S3/Combinatorics/Polycubes/BareChair](BareChair.md)
