# Horizontal and transverse bounds for nineteen shifts

## Abstract

Horizontal and transverse bounds for nineteen shifts

**Definition 1.1 (The nineteen-shift deficit).**

$$\forall r: \operatorname{ZMod}\left(27\right), \operatorname{DeficitNineteen}\left(r\right) = 19\operatorname{val}\left(r\right) + 8\operatorname{max}\left(0, \operatorname{val}\left(r\right) - 9, 2\operatorname{val}\left(r\right) - 27\right) - \operatorname{val}\left(r\right)^2$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviNineteenCertificate.nineteenDeficit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a residue r modulo twenty-seven, val(r) is its natural representative. The inner maximum is the omitted-shift minimum. Natural subtractions truncate at zero.

**Theorem 1.2 (The joint deficit and spread bound).**

$$\forall T: Type, \forall I: \operatorname{Finset}\left(T\right), \forall a: T \to \operatorname{Fin}\left(28\right), \forall b: T \to \operatorname{Fin}\left(28\right), \forall c: T \to \operatorname{Fin}\left(28\right), \forall s: \mathbb{N}, \forall q: \mathbb{N}, \forall h: \mathbb{N}, \forall r: \operatorname{ZMod}\left(27\right), s \in \{7,9,11,13,15,17\} \land \sum_{i \in I} \operatorname{TripleResidue}\left(\operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right) = r \land \sum_{i \in I} \operatorname{TripleHorizontal}\left(s, q, \operatorname{a}\left(i\right), \operatorname{b}\left(i\right), \operatorname{c}\left(i\right)\right) \leq h \land \sum_{i \in I} \operatorname{Spread}\left(\operatorname{val}\left(\operatorname{a}\left(i\right)\right), \operatorname{val}\left(\operatorname{b}\left(i\right)\right), \operatorname{val}\left(\operatorname{c}\left(i\right)\right)\right) \leq q \land q + 1 \leq \operatorname{min}\left(\operatorname{min}\left(\operatorname{val}\left(r\right), 27 - \operatorname{val}\left(r\right)\right), 9\right) \land h \leq (s - 1)q \land h + (19 - s)q < \operatorname{DeficitNineteen}\left(r\right) \implies False$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviNineteenCertificate.strict_nineteen_deficit_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

TripleResidue is the sum of the three occupancies modulo twenty-seven. TripleHorizontal is the refined horizontal cost at prefix size s and cap q from the eighteen-shift certificate. Spread is the largest natural occupancy minus the smallest. The table composition bounds total horizontal cost for a finite set of indices.

Each of the three slice occupancies lies between zero and twenty-seven. Their sum modulo twenty-seven supplies a residue, and their maximum minus their minimum supplies a spread. For each prefix size and directional cap, the occupancy potential at the total residue and spread is bounded by h. The terminal inequalities for nineteen shifts show that this potential plus the remaining directional deficits cannot fall below DeficitNineteen.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviNineteenCertificate.nineteenDeficit`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviNineteenCertificate.strict_nineteen_deficit_impossible`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviEighteenCertificate](JohnsonRaviEighteenCertificate.md)
