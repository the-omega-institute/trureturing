# The Bare Three-Dimensional Chair

## Abstract

Exact subdivision and periodic lattice tiling of the bare three-dimensional chair.

Integer triples are the lower corners of unit cells. Write P for the right-associated product of three copies of the integers.

$$
P = \mathbb{Z} \times \mathbb{Z} \times \mathbb{Z}
$$

**Definition 1.1 (A box with one corner removed).**

$$\forall (s : \mathbb{Z}), \forall (p : P), (\operatorname{cell}\left(s, p\right)) \Leftrightarrow (((0 \le p.1) \land (p.1 < 2 \times s)) \land (((0 \le p.2.1) \land (p.2.1 < 2 \times s)) \land (((0 \le p.2.2) \land (p.2.2 < 2 \times s)) \land (\neg((s \le p.1) \land ((s \le p.2.1) \land (s \le p.2.2)))))))$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/BareChair.cell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At positive scale s, keep the cells of the side-2s box except those in the upper corner cube of side s. At nonpositive scale the set is empty.

**Definition 1.2 (The eight child placements).**

$$\forall (s : \mathbb{Z}), \forall (i : \operatorname{Fin}\left(8\right)), \forall (u : P), \operatorname{place}\left(s, i, u\right) = \operatorname{if}\left((\operatorname{val}\left(i\right) = 7)\right) \operatorname{then}\left((s + u.1, s + u.2.1, s + u.2.2)\right) \operatorname{else}\left((\operatorname{if}\left((\operatorname{mod}\left(\operatorname{val}\left(i\right), 2\right) = 0)\right) \operatorname{then}\left(u.1\right) \operatorname{else}\left((4 \times s - 1 - u.1)\right), \operatorname{if}\left((\operatorname{mod}\left(\operatorname{div}\left(\operatorname{val}\left(i\right), 2\right), 2\right) = 0)\right) \operatorname{then}\left(u.2.1\right) \operatorname{else}\left((4 \times s - 1 - u.2.1)\right), \operatorname{if}\left((\operatorname{div}\left(\operatorname{val}\left(i\right), 4\right) = 0)\right) \operatorname{then}\left(u.2.2\right) \operatorname{else}\left((4 \times s - 1 - u.2.2)\right))\right)$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/BareChair.place` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Index 7 translates a chair by s in every coordinate. The three binary digits of each other index select which axes to reflect. The x, y and z axes use the bits of weights 1, 2 and 4, respectively. Each reflection sends the local cell anchor u to 4s minus 1 minus u. The reflected upper half in that axis starts at 2s.

**Theorem 1.3 (Every placed child cell lies in the parent).**

$$\forall (s : \mathbb{Z}), \forall (a : \operatorname{Fin}\left(8\right) \times P), (\operatorname{cell}\left(s, a.2\right)) \Rightarrow (\operatorname{cell}\left((2 \times s), \operatorname{place}\left(s, a.1, a.2\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/BareChair.child_contained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The central translation and the seven outer placements take each legal local cell into the doubled chair. This implication applies to every placement, including when testing a point outside the parent.

**Theorem 1.4 (Exact subdivision with unique ownership).**

$$\forall (s : \mathbb{Z}), \forall (p : P), (\operatorname{cell}\left((2 \times s), p\right)) \Leftrightarrow (\operatorname{ExistsUnique}\left(((a : \operatorname{Fin}\left(8\right) \times P) \mapsto (\operatorname{cell}\left(s, a.2\right)) \land (\operatorname{place}\left(s, a.1, a.2\right) = p))\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/BareChair.subdivision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a cell in the doubled chair, test whether all three coordinates lie in the half-open interval from s to 3s. Inside this cube subtract s in each axis. Outside, the half of each axis determines the child index and hence the reflections. A reflected child omits exactly the cells in its half-box that would overlap the center. The outer all-upper half-box is absent from the parent. These tests recover both the child and its original cell from every valid placement.

**Definition 1.5 (The integer weight).**

$$\forall (p : P), \operatorname{weight}\left(p\right) = p.1 + 2 \times p.2.1 + 4 \times p.2.2$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/BareChair.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coefficients 1, 2 and 4 read unit-chair coordinates as binary digits.

**Definition 1.6 (The translation subgroup).**

$$\forall (p : P), (p \in shifts) \Leftrightarrow (\operatorname{mod}\left(\operatorname{weight}\left(p\right), 7\right) = 0)$$

*Formalization.* `D5/S3/Combinatorics/Polycubes/BareChair.shifts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The linear weight has coefficients 1, 2 and 4. The shifts form the additive subgroup of triples with weight divisible by seven.

**Theorem 1.7 (Unique decomposition of every lattice point).**

$$\forall (p : P), \operatorname{ExistsUnique}\left(((a : P \times P) \mapsto (a.1 \in shifts) \land ((\operatorname{cell}\left(1, a.2\right)) \land (a.1 + a.2 = p)))\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/BareChair.lattice_tiling` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bare unit chair has one representative for each residue modulo seven. Read the least nonnegative residue of the point's weight in binary to select the representative. Subtract that cell to recover the translation. On the unit chair the weight lies between zero and six and determines all three coordinates.

**Theorem 1.8 (Periods of the unique tiling decomposition).**

$$(\forall (v : P), (\forall (p : P), \forall (a : P \times P), ((a.1 \in shifts) \land ((\operatorname{cell}\left(1, a.2\right)) \land (a.1 + a.2 = p))) \Rightarrow (\forall (b : P \times P), ((b.1 \in shifts) \land ((\operatorname{cell}\left(1, b.2\right)) \land (b.1 + b.2 = p + v))) \Leftrightarrow (b = (a.1 + v, a.2)))) \Leftrightarrow (v \in shifts)) \land ((\forall (v : P), (\forall (t : P), ((t + v) \in shifts) \Leftrightarrow (t \in shifts)) \Leftrightarrow (v \in shifts)) \land ((\neg((7, 0, 0) = 0)) \land ((\forall (p : P), \forall (a : P \times P), ((a.1 \in shifts) \land ((\operatorname{cell}\left(1, a.2\right)) \land (a.1 + a.2 = p))) \Rightarrow (\forall (b : P \times P), ((b.1 \in shifts) \land ((\operatorname{cell}\left(1, b.2\right)) \land (b.1 + b.2 = p + (7, 0, 0)))) \Leftrightarrow (b = (a.1 + (7, 0, 0), a.2)))) \land (\forall (t : P), ((t + (7, 0, 0)) \in shifts) \Leftrightarrow (t \in shifts)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/BareChair.periods` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a point is covered by a shift and a local cell, adding a subgroup vector to the shift gives a decomposition of the translated point with the same local cell. Uniqueness in the lattice tiling forces every decomposition of that point to be this pair. Conversely, take a decomposition of the origin. If the vector preserves the local cell and translates its shift, subtracting the original shift from the new shift shows that the vector belongs to the subgroup. The same vectors preserve the translation set. The axial vector (7,0,0) has weight seven and is nonzero.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChair.cell`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChair.child_contained`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChair.lattice_tiling`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChair.periods`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChair.place`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChair.shifts`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChair.subdivision`
- Truth anchor: `D5/S3/Combinatorics/Polycubes/BareChair.weight`
