# Deficit and occupancy bounds for twenty shifts

## Abstract

Deficit and occupancy bounds for twenty shifts

**Definition 1.1 (The twenty-shift deficit).**

$$\forall r: \operatorname{ZMod}\left(27\right), \operatorname{DeficitTwenty}\left(r\right) = (20 \cdot \operatorname{val}\left(r\right) + 7 \cdot \operatorname{max}\left((\operatorname{val}\left(r\right) - 9), (2 \cdot \operatorname{val}\left(r\right) - 27)\right) - \operatorname{val}\left(r\right)^{2})$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.twentyDeficit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The value of a residue is its natural representative. Natural subtraction truncates at zero. OmittedMin is the maximum of the two omitted-shift lower bounds.

**Theorem 1.2 (Increase from nineteen to twenty shifts).**

$$\forall r: \operatorname{ZMod}\left(27\right), \operatorname{DeficitTwenty}\left(r\right) = \operatorname{DeficitNineteen}\left(r\right) + \operatorname{min}\left(\operatorname{min}\left(\operatorname{val}\left(r\right), (27 - \operatorname{val}\left(r\right))\right), 9\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.twenty_increment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cyclic distance is the smaller of the natural representative and its distance from twenty-seven. The deficit increase is that distance capped at nine.

**Theorem 1.3 (Subadditivity of the deficit).**

$$\forall r , t: \operatorname{ZMod}\left(27\right), \operatorname{DeficitTwenty}\left(r + t\right) \leq \operatorname{DeficitTwenty}\left(r\right) + \operatorname{DeficitTwenty}\left(t\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.subadditive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Addition inside the deficit is in the residue group, and the bound on the right is in the naturals.

**Theorem 1.4 (The score formula in terms of the remainder).**

$$\forall t: \mathbb{N}, (20 \cdot t - \operatorname{DeficitTwenty}\left(\operatorname{Residue}\left(t\right)\right)) = (20 \cdot (t - \operatorname{mod}\left(t, 27\right)) + \operatorname{mod}\left(t, 27\right)^{2} - 7 \cdot \operatorname{max}\left(0, \operatorname{max}\left((\operatorname{mod}\left(t, 27\right) - 9), (2 \cdot \operatorname{mod}\left(t, 27\right) - 27)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.formula` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The residue cast on the left is reduction modulo twenty-seven. All other arithmetic is in the naturals.

**Theorem 1.5 (The twenty-shift cube bound).**

$$\forall D , C: \operatorname{Finset}\left(Cube\right), \operatorname{card}\left(D\right) = 20 \implies \operatorname{CountTriples}\left(D, C\right) + \operatorname{DeficitTwenty}\left(\operatorname{Residue}\left(\operatorname{card}\left(C\right)\right)\right) \leq 20 \cdot \operatorname{card}\left(C\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.cube_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cube is the three-dimensional ternary vector space. CountTriples counts ordered triples with shift in D and both points in C.

**Theorem 1.6 (Initial segments attain the residue bound).**

$$\forall r: \operatorname{ZMod}\left(27\right), \operatorname{card}\left(\operatorname{Initial}\left(\operatorname{val}\left(r\right)\right)\right) = \operatorname{val}\left(r\right) \land \operatorname{CountTriples}\left(\operatorname{Initial}\left(20\right), \operatorname{Initial}\left(\operatorname{val}\left(r\right)\right)\right) + \operatorname{DeficitTwenty}\left(r\right) = 20 \cdot \operatorname{val}\left(r\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.residue_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Initial(k) contains the cube points p with 9 times the representative of p.2 plus 3 times that of p.1.1 plus that of p.1.2 less than k. The construction uses the same twenty shifts for every residue.

**Definition 1.7 (The nineteen-prefix contribution of three slices).**

$$\forall a , b , c: \operatorname{Fin}\left(28\right), \operatorname{LastLocal}\left(a, b, c\right) = \operatorname{DeficitNineteen}\left(\operatorname{Residue}\left(\operatorname{val}\left(a\right)\right)\right) + \operatorname{DeficitNineteen}\left(\operatorname{Residue}\left(\operatorname{val}\left(b\right)\right)\right) + \operatorname{DeficitNineteen}\left(\operatorname{Residue}\left(\operatorname{val}\left(c\right)\right)\right)$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.lastLocal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Val takes the natural representative of a finite index, and Residue reduces a natural number modulo twenty-seven.

**Theorem 1.8 (The nineteen-shift prefix cannot violate the bound).**

$$\forall T: Type, \forall I: \operatorname{Finset}\left(T\right), \forall a , b , c: T \to \operatorname{Fin}\left(28\right), \forall q , h , f: \mathbb{N}, \forall r: \operatorname{ZMod}\left(27\right), \sum_{i \in I} (\operatorname{TripleResidue}\left(\operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)) = r \land \sum_{i \in I} (\operatorname{LastLocal}\left(\operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)) \leq h \land \sum_{i \in I} (\operatorname{Spread}\left(\operatorname{val}\left(\operatorname{a}\left(i\right)\right), \operatorname{val}\left(\operatorname{b}\left(i\right)\right), \operatorname{val}\left(\operatorname{c}\left(i\right)\right)\right)) = f \land f \leq q \land q + 1 \leq \operatorname{min}\left(\operatorname{min}\left(\operatorname{val}\left(r\right), (27 - \operatorname{val}\left(r\right))\right), 9\right) \land h \leq 18 \cdot q \land h + q < \operatorname{DeficitTwenty}\left(r\right) \implies False$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.last_prefix_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

TripleResidue is the sum of the three representatives reduced modulo twenty-seven. Spread is their maximum minus their minimum. The horizontal budget covers the sum of the nineteen-prefix contributions.

**Definition 1.9 (The surviving aggregate rows).**

$$ProfileRows = [(7 , 5 , 4 , 3 , 22) , (7 , 5 , 4 , 4 , 22) , (7 , 8 , 5 , 5 , 30) , (7 , 12 , 6 , 6 , 36) , (9 , 5 , 4 , 4 , 30) , (9 , 8 , 5 , 5 , 40) , (9 , 12 , 6 , 6 , 48) , (11 , 5 , 4 , 4 , 38) , (11 , 8 , 5 , 5 , 50) , (11 , 11 , 8 , 8 , 40) , (11 , 12 , 6 , 6 , 60) , (11 , 13 , 7 , 7 , 54)]$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.profileRows` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The five entries are prefix size, cyclic distance, directional cap, total spread and the horizontal lower bound. The expression is a list in source order.

**Theorem 1.10 (A strict violation forces one of the aggregate rows).**

$$\forall T: Type, \forall I: \operatorname{Finset}\left(T\right), \forall a , b , c: T \to \operatorname{Fin}\left(28\right), \forall s , q , h , f: \mathbb{N}, \forall r: \operatorname{ZMod}\left(27\right), s \in \{7 , 9 , 11 , 13 , 15 , 17\} \land \sum_{i \in I} (\operatorname{TripleResidue}\left(\operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)) = r \land \sum_{i \in I} (\operatorname{TripleHorizontal}\left(s, q, \operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)) \leq h \land \sum_{i \in I} (\operatorname{Spread}\left(\operatorname{val}\left(\operatorname{a}\left(i\right)\right), \operatorname{val}\left(\operatorname{b}\left(i\right)\right), \operatorname{val}\left(\operatorname{c}\left(i\right)\right)\right)) = f \land f \leq q \land q + 1 \leq \operatorname{min}\left(\operatorname{min}\left(\operatorname{val}\left(r\right), (27 - \operatorname{val}\left(r\right))\right), 9\right) \land h \leq (s - 1) \cdot q \land h + (20 - s) \cdot q < \operatorname{DeficitTwenty}\left(r\right) \implies \exists low: \mathbb{N}, low \leq h \land (s , \operatorname{min}\left(\operatorname{val}\left(r\right), (27 - \operatorname{val}\left(r\right))\right) , q , f , low) \in ProfileRows$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.aggregate_profiles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

TripleHorizontal is the refined horizontal deficit from the eighteen-shift certificate at prefix size s and cap q. The finite-family potential is bounded by h, and its lower bound supplies a row whose last entry is at most h.

**Definition 1.11 (The Boolean test for allowed occupancy).**

$$\begin{aligned}\forall s , f: \mathbb{N}, \forall r: \operatorname{ZMod}\left(27\right), \forall a , b , c: \operatorname{Fin}\left(28\right), \operatorname{AllowedOccupancy}\left(s, r, f, a, b, c\right) = true \iff \operatorname{val}\left(a\right) = 0 \land \operatorname{val}\left(b\right) = 0 \land \operatorname{val}\left(c\right) = 0 \lor \operatorname{val}\left(a\right) = 27 \land \operatorname{val}\left(b\right) = 27 \land \operatorname{val}\left(c\right) = 27 \lor \exists x , y , z: \mathbb{N}, (x , y , z) \in \operatorname{Shapes}\left(s, \operatorname{min}\left(\operatorname{val}\left(r\right), (27 - \operatorname{val}\left(r\right))\right), f\right) \land (\operatorname{val}\left(r\right) \leq 13 \land \operatorname{Matches}\left(\operatorname{val}\left(a\right), \operatorname{val}\left(b\right), \operatorname{val}\left(c\right), (x , y , z)\right) \lor 13 < \operatorname{val}\left(r\right) \land \operatorname{Matches}\left((27 - \operatorname{val}\left(a\right)), (27 - \operatorname{val}\left(b\right)), (27 - \operatorname{val}\left(c\right)), (x , y , z)\right))\\\forall a , b , c , x , y , z: \mathbb{N}, \operatorname{Matches}\left(a, b, c, (x , y , z)\right) \iff a + b + c = x + y + z \land \operatorname{min}\left(a, \operatorname{min}\left(b, c\right)\right) = x \land \operatorname{max}\left(a, \operatorname{max}\left(b, c\right)\right) = z\\\operatorname{Shapes}\left(7, 5, 3\right) = [(0 , 2 , 3)]\\\operatorname{Shapes}\left(*, 5, 4\right) = [(0 , 1 , 4)]\\\operatorname{Shapes}\left(7, 8, 5\right) = [(0 , 3 , 5) , (1 , 1 , 6)]\\\operatorname{Shapes}\left(*, 8, 5\right) = [(1 , 1 , 6)]\\\operatorname{Shapes}\left(11, 11, 8\right) = [(1 , 1 , 9)]\\\operatorname{Shapes}\left(11, 12, 6\right) = [(0 , 6 , 6) , (2 , 2 , 8)]\\\operatorname{Shapes}\left(*, 12, 6\right) = [(0 , 6 , 6)]\\\operatorname{Shapes}\left(11, 13, 7\right) = [(2 , 2 , 9)]\\\operatorname{Shapes}\left(*, *, *\right) = []\end{aligned}$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.allowedOccupancy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Matches compares the sum, minimum and maximum. For a sorted triple these determine the multiset of occupancies. The shape table is ordered from top to bottom and uses the first matching row. The symbol ∗ matches any value in its own argument position. An empty or full triple passes in either orientation.

**Theorem 1.12 (Each marked fiber passes the occupancy test).**

$$\forall T: Type, \forall I: \operatorname{Finset}\left(T\right), \forall a , b , c: T \to \operatorname{Fin}\left(28\right), \forall s , q , h , f: \mathbb{N}, \forall r: \operatorname{ZMod}\left(27\right), s \in \{7 , 9 , 11 , 13 , 15 , 17\} \land \sum_{i \in I} (\operatorname{TripleResidue}\left(\operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)) = r \land \sum_{i \in I} (\operatorname{TripleHorizontal}\left(s, q, \operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)) \leq h \land \sum_{i \in I} (\operatorname{Spread}\left(\operatorname{val}\left(\operatorname{a}\left(i\right)\right), \operatorname{val}\left(\operatorname{b}\left(i\right)\right), \operatorname{val}\left(\operatorname{c}\left(i\right)\right)\right)) = f \land f \leq q \land q + 1 \leq \operatorname{min}\left(\operatorname{min}\left(\operatorname{val}\left(r\right), (27 - \operatorname{val}\left(r\right))\right), 9\right) \land h \leq (s - 1) \cdot q \land h + (20 - s) \cdot q < \operatorname{DeficitTwenty}\left(r\right) \implies \forall j: T, j \in I \implies \operatorname{AllowedOccupancy}\left(s, r, f, \operatorname{a}\left(j\right), \operatorname{b}\left(j\right), \operatorname{c}\left(j\right)\right) = true$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.forced_occupancy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bounds on the selected fiber and its complement in the index set use the same total residue, spread and horizontal budget as the aggregate row.

**Definition 1.13 (The minimum and maximum of three slices).**

$$\forall a , b , c , lo , hi: \mathbb{N}, \operatorname{SliceShape}\left(a, b, c, lo, hi\right) \iff \operatorname{min}\left(a, \operatorname{min}\left(b, c\right)\right) = lo \land \operatorname{max}\left(a, \operatorname{max}\left(b, c\right)\right) = hi$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.SliceShape` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Only the minimum and maximum of the three natural occupancies are specified.

**Definition 1.14 (The small-residue partial-fiber pattern).**

$$\forall m , a , b , c: \mathbb{N}, \operatorname{PartialPattern}\left(m, a, b, c\right) \iff m = 5 \lor m = 8 \lor m = 11 \land \operatorname{SliceShape}\left(a, b, c, 1, 9\right) \lor m = 12 \land (\operatorname{SliceShape}\left(a, b, c, 0, 6\right) \lor \operatorname{SliceShape}\left(a, b, c, 2, 8\right)) \lor m = 13 \land \operatorname{SliceShape}\left(a, b, c, 2, 9\right)$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.PartialPattern` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The residues five and eight impose no additional minimum or maximum in this predicate.

**Theorem 1.15 (Occupancy in the smaller orientation).**

$$\forall s , m , q , f , low: \mathbb{N}, \forall a , b , c: \operatorname{Fin}\left(28\right), (s , m , q , f , low) \in ProfileRows \land \operatorname{AllowedOccupancy}\left(s, \operatorname{Residue}\left(m\right), f, a, b, c\right) = true \implies \operatorname{val}\left(a\right) + \operatorname{val}\left(b\right) + \operatorname{val}\left(c\right) = 0 \lor \operatorname{val}\left(a\right) + \operatorname{val}\left(b\right) + \operatorname{val}\left(c\right) = 81 \lor (\operatorname{val}\left(a\right) + \operatorname{val}\left(b\right) + \operatorname{val}\left(c\right) = m \land \operatorname{Spread}\left(\operatorname{val}\left(a\right), \operatorname{val}\left(b\right), \operatorname{val}\left(c\right)\right) = f \land \operatorname{PartialPattern}\left(m, \operatorname{val}\left(a\right), \operatorname{val}\left(b\right), \operatorname{val}\left(c\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.occupancy_data` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A row and a successful occupancy test give an empty fiber, a full fiber, or a partial fiber of size m with spread f and the specified pattern.

**Theorem 1.16 (Consequences of a surviving row).**

$$\forall s , m , q , f , low: \mathbb{N}, (s , m , q , f , low) \in ProfileRows \implies 0 < f \land (m = 5 \lor m = 8 \lor m = 11 \lor m = 12 \lor m = 13) \land (m = 12 \implies q = 6 \land low = (s - 1) \cdot q) \land (m = 11 \implies s = 11 \land q = 8 \land low = 40) \land (m = 13 \implies s = 11 \land q = 7 \land low = 54)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.row_data` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every row has positive spread. The larger three listed residues supply the additional cap and budget equalities.

**Definition 1.17 (Nineteen-prefix residue potential).**

$$\forall r: \operatorname{ZMod}\left(27\right), \forall f: \mathbb{N}, \operatorname{Last}\left(r, f\right) = \operatorname{GetD}\left(\operatorname{GetD}\left(LastRows, f, []\right), \operatorname{val}\left(r\right), 1000\right)$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.last` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

LastRows is the checked two-dimensional array indexed by spread and natural residue. The outer lookup defaults to the empty array and the inner lookup defaults to 1000.

**Theorem 1.18 (Nineteen-prefix family potential lower bound).**

$$\forall T: Type, \forall I: \operatorname{Finset}\left(T\right), \forall a , b , c: T \to \operatorname{Fin}\left(28\right), \sum_{i \in I} (\operatorname{Spread}\left(\operatorname{val}\left(\operatorname{a}\left(i\right)\right), \operatorname{val}\left(\operatorname{b}\left(i\right)\right), \operatorname{val}\left(\operatorname{c}\left(i\right)\right)\right)) \leq 8 \implies \operatorname{Last}\left(\sum_{i \in I} (\operatorname{TripleResidue}\left(\operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right)), \sum_{i \in I} (\operatorname{Spread}\left(\operatorname{val}\left(\operatorname{a}\left(i\right)\right), \operatorname{val}\left(\operatorname{b}\left(i\right)\right), \operatorname{val}\left(\operatorname{c}\left(i\right)\right)\right))\right) \leq \sum_{i \in I} (\operatorname{LastLocal}\left(\operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.last_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same finite index set supplies both the total residue and the total spread.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.PartialPattern`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.SliceShape`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.aggregate_profiles`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.allowedOccupancy`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.cube_upper`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.forced_occupancy`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.formula`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.last`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.lastLocal`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.last_prefix_impossible`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.last_sum`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.occupancy_data`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.profileRows`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.residue_attainment`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.row_data`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.subadditive`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.twentyDeficit`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.twenty_increment`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviEighteenShiftMaximum](JohnsonRaviEighteenShiftMaximum.md)
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviNineteenCertificate](JohnsonRaviNineteenCertificate.md)
