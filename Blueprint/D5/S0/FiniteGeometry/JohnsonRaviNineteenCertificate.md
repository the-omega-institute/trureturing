# Horizontal and transverse bounds for nineteen shifts

## Abstract

Horizontal and transverse bounds for nineteen shifts

**Theorem 1.1 (The joint deficit and spread bound).**

$$s \in \{7,9,11,13,15,17\} \land R = r \land H \leq h \land G \leq q \land q + 1 \leq \operatorname{min}\left(\operatorname{d}\left(r\right), 9\right) \land h \leq (s - 1)q \land h + (19 - s)q < \operatorname{DeficitNineteen}\left(r\right) \implies False$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviNineteenCertificate.strict_nineteen_deficit_impossible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be a finite set of indices, and let a, b and c be occupancy functions with values in Fin 28. Write R for the sum of their triple residues in Z/27Z, H for the sum of the refined horizontal bounds at prefix size s and cap q, and G for the sum of the spreads. Let h be a natural horizontal budget, r a residue, and d its cyclic distance from zero. If m is the representative of r in the range zero through twenty-six, DeficitNineteen is 19m plus eight times max(0,m-9,2m-27), minus the square of m. All natural subtractions truncate at zero.

Each of the three slice occupancies lies between zero and twenty-seven. Their sum modulo twenty-seven supplies a residue, and their maximum minus their minimum supplies a spread. For each prefix size and directional cap, the occupancy potential at the total residue and spread is bounded by h. The terminal inequalities for nineteen shifts show that this potential plus the remaining directional deficits cannot fall below DeficitNineteen.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviNineteenCertificate.strict_nineteen_deficit_impossible`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviEighteenCertificate](JohnsonRaviEighteenCertificate.md)
