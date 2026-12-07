# Deficit and occupancy bounds for twenty-one shifts

## Abstract

Deficit and occupancy bounds for twenty-one shifts

**Definition 1.1 (The twenty-one-shift deficit).**

$$\forall r: \operatorname{ZMod}\left(27\right), \operatorname{DeficitTwentyOne}\left(r\right) = (21 \cdot \operatorname{val}\left(r\right) + 6 \cdot \operatorname{max}\left((\operatorname{val}\left(r\right) - 9), (2 \cdot \operatorname{val}\left(r\right) - 27)\right) - \operatorname{val}\left(r\right)^{2})$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.twentyOneDeficit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The natural representative of a residue is used and subtraction truncates at zero.

**Theorem 1.2 (Increase from twenty to twenty-one shifts).**

$$\forall r: \operatorname{ZMod}\left(27\right), \operatorname{DeficitTwentyOne}\left(r\right) = \operatorname{DeficitTwenty}\left(r\right) + \operatorname{min}\left(\operatorname{min}\left(\operatorname{val}\left(r\right), (27 - \operatorname{val}\left(r\right))\right), 9\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.increment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The increment is the cyclic distance capped at nine.

**Theorem 1.3 (Cyclic subadditivity).**

$$\forall r , t: \operatorname{ZMod}\left(27\right), \operatorname{DeficitTwentyOne}\left(r + t\right) \leq \operatorname{DeficitTwentyOne}\left(r\right) + \operatorname{DeficitTwentyOne}\left(t\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.subadditive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Addition inside the deficit takes place modulo twenty-seven.

**Theorem 1.4 (The exact score formula).**

$$\forall t: \mathbb{N}, (21 \cdot t - \operatorname{DeficitTwentyOne}\left(\operatorname{Residue}\left(t\right)\right)) = (21 \cdot (t - \operatorname{mod}\left(t, 27\right)) + \operatorname{mod}\left(t, 27\right)^{2} - 6 \cdot \operatorname{max}\left(0, \operatorname{max}\left((\operatorname{mod}\left(t, 27\right) - 9), (2 \cdot \operatorname{mod}\left(t, 27\right) - 27)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Residue reduces a natural number modulo twenty-seven.

**Theorem 1.5 (Evenness of the deficit).**

$$\forall r: \operatorname{ZMod}\left(27\right), \operatorname{Even}\left(\operatorname{DeficitTwentyOne}\left(r\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This supplies the two-unit strict margin at an odd number of shifts.

**Theorem 1.6 (Symmetry of the deficit).**

$$\forall r: \operatorname{ZMod}\left(27\right), \operatorname{DeficitTwentyOne}\left(-r\right) = \operatorname{DeficitTwentyOne}\left(r\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Negation is in the cyclic residue group.

**Theorem 1.7 (Initial segments attain the residue count).**

$$\forall r: \operatorname{ZMod}\left(27\right), \operatorname{card}\left(\operatorname{Initial}\left(\operatorname{val}\left(r\right)\right)\right) = \operatorname{val}\left(r\right) \land \operatorname{CountTriples}\left(\operatorname{Initial}\left(21\right), \operatorname{Initial}\left(\operatorname{val}\left(r\right)\right)\right) + \operatorname{DeficitTwentyOne}\left(r\right) = 21 \cdot \operatorname{val}\left(r\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.residue_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Initial(k) is the base-three initial segment of the cube.

**Definition 1.8 (Surviving aggregate rows).**

$$ProfileRows = [(7 , 8 , 5 , 5 , 30) , (7 , 11 , 6 , 6 , 36) , (7 , 12 , 6 , 6 , 36) , (9 , 8 , 5 , 5 , 40) , (9 , 11 , 6 , 6 , 48) , (9 , 12 , 6 , 6 , 48) , (11 , 8 , 5 , 5 , 50) , (11 , 10 , 7 , 7 , 44) , (11 , 11 , 6 , 6 , 60) , (11 , 12 , 6 , 6 , 60) , (11 , 13 , 7 , 7 , 54)]$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.profileRows` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The entries are prefix size, smaller residue, cap, spread and horizontal lower bound.

**Theorem 1.9 (Nineteen-shift prefix exclusion).**

$$\forall T: Type, \forall I: \operatorname{Finset}\left(T\right), \forall a , b , c: T \to \operatorname{Fin}\left(28\right), \forall q , h , f: \mathbb{N}, \forall r: \operatorname{ZMod}\left(27\right), \sum_{i \in I} (\operatorname{TripleResidue}\left(\operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)) = r \land \sum_{i \in I} (\operatorname{LastLocal}\left(\operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)) \leq h \land \sum_{i \in I} (\operatorname{Spread}\left(\operatorname{val}\left(\operatorname{a}\left(i\right)\right), \operatorname{val}\left(\operatorname{b}\left(i\right)\right), \operatorname{val}\left(\operatorname{c}\left(i\right)\right)\right)) = f \land f \leq q \land q + 2 \leq \operatorname{min}\left(\operatorname{min}\left(\operatorname{val}\left(r\right), (27 - \operatorname{val}\left(r\right))\right), 9\right) \land h \leq 18 \cdot q \land h + 2 \cdot q + 2 \leq \operatorname{DeficitTwentyOne}\left(r\right) \implies False$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.last_prefix_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The verified table excludes every possible nineteen-shift prefix in a strict violation.

**Theorem 1.10 (Aggregate row reduction).**

$$\forall T: Type, \forall I: \operatorname{Finset}\left(T\right), \forall a , b , c: T \to \operatorname{Fin}\left(28\right), \forall s , q , h , f: \mathbb{N}, \forall r: \operatorname{ZMod}\left(27\right), s \in \{7 , 9 , 11 , 13 , 15 , 17\} \land \sum_{i \in I} (\operatorname{TripleResidue}\left(\operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)) = r \land \sum_{i \in I} (\operatorname{TripleHorizontal}\left(s, q, \operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)) \leq h \land \sum_{i \in I} (\operatorname{Spread}\left(\operatorname{val}\left(\operatorname{a}\left(i\right)\right), \operatorname{val}\left(\operatorname{b}\left(i\right)\right), \operatorname{val}\left(\operatorname{c}\left(i\right)\right)\right)) = f \land f \leq q \land q + 2 \leq \operatorname{min}\left(\operatorname{min}\left(\operatorname{val}\left(r\right), (27 - \operatorname{val}\left(r\right))\right), 9\right) \land h \leq (s - 1) \cdot q \land h + (21 - s) \cdot q + 2 \leq \operatorname{DeficitTwentyOne}\left(r\right) \implies \exists low: \mathbb{N}, low \leq h \land (s , \operatorname{min}\left(\operatorname{val}\left(r\right), (27 - \operatorname{val}\left(r\right))\right) , q , f , low) \in ProfileRows$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.aggregate_profiles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The verified finite family lower bound implies membership in the row table.

**Definition 1.11 (Partial fiber occupancies).**

$$\forall s , m , a , b , c: \mathbb{N}, \operatorname{PartialPattern}\left(s, m, a, b, c\right) \iff ((m = 8 \land a + b + c = 8 \land ((\operatorname{min}\left(a, \operatorname{min}\left(b, c\right)\right) = 1 \land \operatorname{max}\left(a, \operatorname{max}\left(b, c\right)\right) = 6) \lor (s = 7 \land (\operatorname{min}\left(a, \operatorname{min}\left(b, c\right)\right) = 0 \land \operatorname{max}\left(a, \operatorname{max}\left(b, c\right)\right) = 5)))) \lor (m = 10 \land a + b + c = 10 \land (\operatorname{min}\left(a, \operatorname{min}\left(b, c\right)\right) = 1 \land \operatorname{max}\left(a, \operatorname{max}\left(b, c\right)\right) = 8)) \lor (m = 11 \land a + b + c = 11 \land (\operatorname{min}\left(a, \operatorname{min}\left(b, c\right)\right) = 0 \land \operatorname{max}\left(a, \operatorname{max}\left(b, c\right)\right) = 6)) \lor (m = 12 \land a + b + c = 12 \land ((\operatorname{min}\left(a, \operatorname{min}\left(b, c\right)\right) = 0 \land \operatorname{max}\left(a, \operatorname{max}\left(b, c\right)\right) = 6) \lor (s = 11 \land (\operatorname{min}\left(a, \operatorname{min}\left(b, c\right)\right) = 2 \land \operatorname{max}\left(a, \operatorname{max}\left(b, c\right)\right) = 8)))) \lor (m = 13 \land ((a + b + c = 13 \land (\operatorname{min}\left(a, \operatorname{min}\left(b, c\right)\right) = 2 \land \operatorname{max}\left(a, \operatorname{max}\left(b, c\right)\right) = 9)) \lor (a + b + c = 67 \land (\operatorname{min}\left(a, \operatorname{min}\left(b, c\right)\right) = 20 \land \operatorname{max}\left(a, \operatorname{max}\left(b, c\right)\right) = 27)))))$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.PartialPattern` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The pattern specifies the total, minimum and maximum of the three slices.

**Theorem 1.12 (Forced occupancy in every fiber).**

$$\forall T: Type, \forall I: \operatorname{Finset}\left(T\right), \forall a , b , c: T \to \operatorname{Fin}\left(28\right), \forall s , q , h , f: \mathbb{N}, \forall r: \operatorname{ZMod}\left(27\right), \operatorname{val}\left(r\right) \leq 13 \land s \in \{7 , 9 , 11 , 13 , 15 , 17\} \land \sum_{i \in I} (\operatorname{TripleResidue}\left(\operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)) = r \land \sum_{i \in I} (\operatorname{TripleHorizontal}\left(s, q, \operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)) \leq h \land \sum_{i \in I} (\operatorname{Spread}\left(\operatorname{val}\left(\operatorname{a}\left(i\right)\right), \operatorname{val}\left(\operatorname{b}\left(i\right)\right), \operatorname{val}\left(\operatorname{c}\left(i\right)\right)\right)) = f \land f \leq q \land q + 2 \leq \operatorname{min}\left(\operatorname{min}\left(\operatorname{val}\left(r\right), (27 - \operatorname{val}\left(r\right))\right), 9\right) \land h \leq (s - 1) \cdot q \land h + (21 - s) \cdot q + 2 \leq \operatorname{DeficitTwentyOne}\left(r\right) \implies \forall j: T, j \in I \implies (\operatorname{val}\left(\operatorname{a}\left(j\right)\right) + \operatorname{val}\left(\operatorname{b}\left(j\right)\right) + \operatorname{val}\left(\operatorname{c}\left(j\right)\right) = 0 \lor \operatorname{val}\left(\operatorname{a}\left(j\right)\right) + \operatorname{val}\left(\operatorname{b}\left(j\right)\right) + \operatorname{val}\left(\operatorname{c}\left(j\right)\right) = 81 \lor \operatorname{PartialPattern}\left(s, \operatorname{val}\left(r\right), \operatorname{val}\left(\operatorname{a}\left(j\right)\right), \operatorname{val}\left(\operatorname{b}\left(j\right)\right), \operatorname{val}\left(\operatorname{c}\left(j\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.forced_occupancy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The chosen fiber is empty, full or one of the partial patterns.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.PartialPattern`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.aggregate_profiles`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.even`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.forced_occupancy`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.formula`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.increment`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.last_prefix_impossible`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.neg`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.profileRows`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.residue_attainment`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.subadditive`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.twentyOneDeficit`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyShiftMaximum](JohnsonRaviTwentyShiftMaximum.md)
