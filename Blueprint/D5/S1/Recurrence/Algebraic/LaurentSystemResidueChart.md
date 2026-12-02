# Uniform residues for the ratio recurrence

## Abstract

Five-step residue transition for Svinin's rational ratio map.

**Definition 1.1 (Ratio update).**

Lean statement: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.step`

*Formalization.* `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.step` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For consecutive ratios v and w the next ratio is (4w + 2)/(vw(w + 4)).

**Definition 1.2 (Rational residue modulo 8).**

Lean statement: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.Res`

*Formalization.* `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.Res` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Res(q,r) means there are integers a and b with q = a/b, b odd, and a congruent to rb modulo 8.

**Definition 1.3 (Ratio block).**

Lean statement: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.ratioBlock`

*Formalization.* `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.ratioBlock` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Start at u and w/2 and iterate the ratio update. The block is indexed from zero.

**Definition 1.4 (First input residue).**

Lean statement: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.inputU`

*Formalization.* `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.inputU` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The required residue of u is 1 when the Boolean chart label is true and 3 when it is false.

**Definition 1.5 (Second input residue).**

Lean statement: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.inputW`

*Formalization.* `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.inputW` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The required residue of w is 3 when the chart label is true and 1 when it is false.

**Definition 1.6 (Ratio valuations).**

Lean statement: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.ratioVals`

*Formalization.* `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.ratioVals` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In index order from 0 through 4 the entries are (0, −1, 5, −5, 2) for true and (0, −1, 4, −4, 2) for false.

**Definition 1.7 (Valuations after adding four).**

Lean statement: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.shiftVals`

*Formalization.* `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.shiftVals` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In index order from 0 through 5 the entries are (0, −1, 2, −5, 4, 0) for true and (0, −1, 2, −4, 3, 0) for false.

**Theorem 1.8 (Five-step transition and valuations).**

$$\forall e \in \mathit{Bool},\; \forall u \in \mathbb{Q},\; \forall w \in \mathbb{Q},\; \left(0<u \land \left(0<w \land \left(\operatorname{Res}\left(u, \operatorname{inputU}\left(e\right)\right) \land \operatorname{Res}\left(w, \operatorname{inputW}\left(e\right)\right)\right)\right)\right) \Rightarrow \left(\operatorname{Res}\left(\operatorname{ratioBlock}\left(u, w, 5\right), \operatorname{inputU}\left(\neg e\right)\right) \land \left(\operatorname{Res}\left(2 \cdot \operatorname{ratioBlock}\left(u, w, 6\right), \operatorname{inputW}\left(\neg e\right)\right) \land \left(\left(\forall i \in \operatorname{Fin}\left(5\right),\; \operatorname{valTwo}\left(\operatorname{ratioBlock}\left(u, w, i\right)\right) = \operatorname{ratioVals}\left(e, i\right)\right) \land \left(\forall i \in \operatorname{Fin}\left(6\right),\; \operatorname{valTwo}\left(4 + \operatorname{ratioBlock}\left(u, w, i\right)\right) = \operatorname{shiftVals}\left(e, i\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.chart_transition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here valTwo is the 2-adic valuation on the rationals. For any positive rational inputs with the required residues, the pair consisting of ratio 5 and twice ratio 6 has the opposite chart's residues. The listed ratio and shifted valuations hold throughout their respective index ranges.

Factored rational identities express ratios 2 through 6 using polynomials in the two inputs. In particular ratio 2 equals 8(w + 1)/(uw(w + 8)). The denominator is a 2-adic unit, while w + 1 has valuation 2 when w has residue 3 and valuation 1 when w has residue 1. This gives valuation 5 or 4 at index 2 uniformly in the positive rational inputs.

## References

- Truth anchor: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.Res`
- Truth anchor: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.chart_transition`
- Truth anchor: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.inputU`
- Truth anchor: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.inputW`
- Truth anchor: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.ratioBlock`
- Truth anchor: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.ratioVals`
- Truth anchor: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.shiftVals`
- Truth anchor: `D5/S1/Recurrence/Algebraic/LaurentSystemResidueChart.step`
