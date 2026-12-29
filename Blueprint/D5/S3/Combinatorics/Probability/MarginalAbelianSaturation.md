# Prescribed modular saturation constraints from sparse categorical incidence

## Abstract

MarginalAbelianSaturation

**Theorem 1.1 (Signed lattice witness for one modulus).**

Lean statement: `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.signed_lattice`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.signed_lattice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the pair of cycles, an auxiliary alternating matching may carry opposite signed counts. Every integral residue gives a signed table at the unit target, establishing membership in the incidence-column lattice without asserting a nonnegative realization.

**Theorem 1.2 (Exact divisibility obstruction for one modulus).**

Lean statement: `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.block_dvd_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.block_dvd_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Uniform first and second cycle margins force a constant matching allocation on each cycle. Zero auxiliary margins force all its nonnegative entries to vanish. At a nonnegative scale m, the remaining prescribed third margin is realizable precisely when the cycle half-length divides m times the residue.

**Theorem 1.3 (Signed lattice witnesses on the actual dependent carrier).**

Lean statement: `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.actual_signed_family`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.actual_signed_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an arbitrary finite indexed family of moduli and integral residues, combine the signed cyclic witnesses on the literal dependent sum of cell carriers. All first and second owner margins and all nondefault third-owner margins have the specified unit target.

**Theorem 1.4 (Exact simultaneous marginal saturation constraints).**

Lean statement: `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.actual_family_divisibility`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.actual_family_divisibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With prescribed residues between zero and their respective cycle half-lengths, there is a nonnegative integer table on the actual dependent carrier at scale m if and only if every modulus divides m times its residue. This uses literal categorical marginal maps with one shared default third category, not an independently abstracted congruence model.

**Theorem 1.5 (The shared default margin is determined exactly).**

Lean statement: `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.actual_default_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.actual_default_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The total first-owner mass and the named nondefault third-owner masses determine the remaining common default category. Its prescribed count equals the sum of the differences between the moduli and their residues, multiplied by the scale.

**Theorem 1.6 (A positive feasible saturation scale).**

Lean statement: `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.family_positive_multiple`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.family_positive_multiple` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an arbitrary finite family of permitted residues, the product of the cycle half-lengths yields a positive feasible scale. Together with the unit signed witness this proves membership of the target in the normalization of its marginal semigroup. It does not assert that all entries of the resulting table are strictly positive.

The accompanying written argument identifies the obstruction lattice quotient with an arbitrary finite direct product of cyclic groups, and the least positive scale with the order of the residue element. The sharp realization bound for arbitrary balanced integer imbalance matrices is also written-level. These group-theoretic identifications and arbitrary-matrix claims are not separately formalized by the Lean declarations. Auxiliary cycle margins are deliberately zero; no claim is made for unrestricted full Cartesian tables or a fully positive target on the auxiliary support.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.actual_default_margin`
- Truth anchor: `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.actual_family_divisibility`
- Truth anchor: `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.actual_signed_family`
- Truth anchor: `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.block_dvd_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.family_positive_multiple`
- Truth anchor: `D5/S3/Combinatorics/Probability/MarginalAbelianSaturation.signed_lattice`
- Dependency: [D5/S3/Combinatorics/Probability/FixedAlphabetMarkov](FixedAlphabetMarkov.md)
