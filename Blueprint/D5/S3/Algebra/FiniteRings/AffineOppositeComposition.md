# Opposite Compositions of Affine Line Maps

## Abstract

Classify ordered pairs of affine maps of the scalar line with both compositions prescribed.

**Definition 1.1 (An affine line map).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.affine`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.affine` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Over a commutative ring, the affine map with multiplier a and translation b sends x to ax + b. A zero multiplier gives a constant map.

**Definition 1.2 (Coordinates of every affine map).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.coordinates`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.coordinates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The affine self-maps of the scalar line are in bijection with coefficient pairs. Evaluation at zero gives the translation. Subtracting it from the value at one gives the multiplier.

**Definition 1.3 (The simultaneous composition fiber).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.Fiber`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.Fiber` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An element is an ordered pair (A,B) of affine self-maps such that B after A is P and A after B is Q.

**Definition 1.4 (The remaining three coefficients).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.Parameters`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.Parameters` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Write P=(a,b), Q=(a',d), A=(u,v), and B=(s,t). The three retained coefficients u,v,s satisfy a'=a, us=a and d=ub+(1-a)v.

**Definition 1.5 (Parametrization by elimination).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.fiberEquivParameters`

*Formalization.* `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.fiberEquivParameters` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Over a commutative ring, the simultaneous composition fiber is equivalent to the three-coefficient parameter set. The inverse constructs the second translation as t=b-sv.

**Theorem 1.6 (Exact compatibility over a field).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.fiber_nonempty_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.fiber_nonempty_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fiber is inhabited exactly when a'=a and, if a=1, the translations b and d are either both zero or both nonzero.

For a different from one, choose a multiplier pair with product a and solve for v by dividing by 1-a. When a=1 the first multiplier must be nonzero and d=ub. For nonzero b and d choose u=d/b; for two zero translations any nonzero u works.

**Theorem 1.7 (Cardinality over a finite field).**

Lean statement: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.card_fiber`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.card_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field of size q, incompatible data have count zero. With equal multipliers, the count is 2q-1 at a=0, q-1 at a different from zero and one, q(q-1) at a=1 with both translations zero, and q at a=1 with both translations nonzero.

If a differs from one, each multiplier pair has unique translations. For product zero, split the pairs into u=0 with arbitrary s, and nonzero u with s=0. For nonzero product choose a unit u and solve for s. At a=1 the translation v is free, and the multiplier u is free among units in the zero-translation case and fixed in the nonzero-translation case.

## References

- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.Fiber`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.Parameters`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.affine`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.card_fiber`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.coordinates`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.fiberEquivParameters`
- Truth anchor: `D5/S3/Algebra/FiniteRings/AffineOppositeComposition.fiber_nonempty_iff`
