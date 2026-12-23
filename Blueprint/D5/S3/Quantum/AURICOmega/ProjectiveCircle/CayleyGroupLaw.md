# Group law and Cayley map on the rational projective line

## Abstract

The product of integer pairs, the Cayley map to the rational circle, its fibers and its range.

A pair (p, q) stands for the Gaussian integer q + ip. The product of (p, q) and (r, s) is the pair (ps + qr, qs - pr). The Cayley coordinates are X = (q squared - p squared) / (p squared + q squared) and Y = 2pq / (p squared + q squared). A fraction here has a positive denominator, and there is one further value called undefined, taken by both coordinates at the zero pair. Equivalence of fractions is equality of rational numbers by cross multiplication, and undefined is equivalent only to itself.

The theorem D5/S3/Quantum/AURICOmega/OmegaCircleClosure.cayley_circle_unit places the image of every nonzero pair on the unit circle. Together with the closure, composition, fiber and range statements below, it says that the Cayley map is a bijective homomorphism from projective classes of nonzero pairs onto the rational unit circle.

**Theorem 1.1 (Nonzero pairs are closed under multiplication).**

$$\forall p \in \mathbb{Z}, q \in \mathbb{Z}, r \in \mathbb{Z}, s \in \mathbb{Z},\; (p \ne 0 \lor q \ne 0) \Rightarrow \left((r \ne 0 \lor s \ne 0) \Rightarrow (\operatorname{fst}\left(\operatorname{projectiveMul}\left(p, q, r, s\right)\right) \ne 0 \lor \operatorname{snd}\left(\operatorname{projectiveMul}\left(p, q, r, s\right)\right) \ne 0)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.projective_mul_nonzero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The squared norm of the product is the product of the squared norms, so it is positive. Here fst and snd name the two coordinates p and q of a pair.

**Theorem 1.2 (Multiplication of pairs is commutative).**

$$\forall a \in Pairs, b \in Pairs,\; a \cdot b = b \cdot a$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.projective_mul_comm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The equality holds coordinatewise for integer pairs, before passing to projective classes.

**Theorem 1.3 (Multiplication of pairs is associative).**

$$\forall a \in Pairs, b \in Pairs, c \in Pairs,\; (a \cdot b) \cdot c = a \cdot (b \cdot c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.projective_mul_assoc` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expanding both sides gives the same four signed products in each coordinate.

**Theorem 1.4 (Squaring is multiplicative).**

$$\forall a \in Pairs, b \in Pairs,\; (a \cdot b) \cdot (a \cdot b) = (a \cdot a) \cdot (b \cdot b)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.projective_mul_square` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The square of (p, q) is the pair (2pq, q squared - p squared). The equality is therefore the integer composition law for the two Cayley numerators.

**Theorem 1.5 (The Cayley map is multiplicative).**

$$\forall p \in \mathbb{Z}, q \in \mathbb{Z}, r \in \mathbb{Z}, s \in \mathbb{Z},\; \operatorname{Equivalent}\left(\operatorname{X}\left(\operatorname{fst}\left(\operatorname{projectiveMul}\left(p, q, r, s\right)\right), \operatorname{snd}\left(\operatorname{projectiveMul}\left(p, q, r, s\right)\right)\right), \operatorname{X}\left(p, q\right) \cdot \operatorname{X}\left(r, s\right) - \operatorname{Y}\left(p, q\right) \cdot \operatorname{Y}\left(r, s\right)\right) \land \operatorname{Equivalent}\left(\operatorname{Y}\left(\operatorname{fst}\left(\operatorname{projectiveMul}\left(p, q, r, s\right)\right), \operatorname{snd}\left(\operatorname{projectiveMul}\left(p, q, r, s\right)\right)\right), \operatorname{Y}\left(p, q\right) \cdot \operatorname{X}\left(r, s\right) + \operatorname{X}\left(p, q\right) \cdot \operatorname{Y}\left(r, s\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.cayley_compose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The square of a product is the product of squares, and squared norms multiply. If one pair is zero, both sides are undefined and equivalent.

**Theorem 1.6 (Fibers are projective classes).**

$$\forall p \in \mathbb{Z}, q \in \mathbb{Z}, r \in \mathbb{Z}, s \in \mathbb{Z},\; (p \ne 0 \lor q \ne 0) \Rightarrow \left((r \ne 0 \lor s \ne 0) \Rightarrow \left((\operatorname{Equivalent}\left(\operatorname{X}\left(p, q\right), \operatorname{X}\left(r, s\right)\right) \land \operatorname{Equivalent}\left(\operatorname{Y}\left(p, q\right), \operatorname{Y}\left(r, s\right)\right)) \Leftrightarrow \operatorname{ProjectivelyEquivalent}\left(p, q, r, s\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.cayley_equivalent_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Projective equivalence means that both pairs are nonzero and ps = rq. From equal coordinates one recovers the ratios of q squared and pq to the squared norm, which determine the pair up to a common factor.

**Theorem 1.7 (Every rational point of the circle is attained).**

$$\forall x \in \mathbb{Q}, y \in \mathbb{Q},\; \operatorname{Equivalent}\left(x \cdot x + y \cdot y, 1\right) \Rightarrow \left(\exists p \in \mathbb{Z}, q \in \mathbb{Z},\; (p \ne 0 \lor q \ne 0) \land \left(\operatorname{Equivalent}\left(\operatorname{X}\left(p, q\right), x\right) \land \operatorname{Equivalent}\left(\operatorname{Y}\left(p, q\right), y\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.cayley_surjective` (`✓ std3`). ∎

*Citation.* Keith Conrad (2026). *Linear independence of characters*. URL: <https://kconrad.math.uconn.edu/blurbs/galoistheory/linearchar.pdf>.

*Commentary.*

Write x = a/n and y = b/n. If n + a is nonzero the pair (b, n + a) works. Otherwise the point is (-1, 0) and comes from (1, 0). The circle equation excludes the undefined value, so x and y range over the rational numbers.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.cayley_compose`
- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.cayley_equivalent_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.cayley_surjective`
- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.projective_mul_assoc`
- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.projective_mul_comm`
- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.projective_mul_nonzero`
- Truth anchor: `D5/S3/Quantum/AURICOmega/ProjectiveCircle/CayleyGroupLaw.projective_mul_square`
