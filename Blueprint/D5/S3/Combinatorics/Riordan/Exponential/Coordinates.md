# Common-substitution coordinates

## Abstract

The group law and simultaneous diagonalization in common-substitution coordinates.

**Definition 1.1 (Coordinate tuples).**

Lean statement: `D5/S3/Combinatorics/Riordan/Exponential/Coordinates.Coordinates`

*Formalization.* `D5/S3/Combinatorics/Riordan/Exponential/Coordinates.Coordinates` (`✓ std3`).

*Citation.* Tian-Xiao He (2026). *Exponential Double and Multiple Riordan Arrays as Fiber Products*. DOI: [10.48550/arXiv.2611.17748](https://doi.org/10.48550/arXiv.2611.17748). URL: <https://arxiv.org/abs/2611.17748v1>.

*Commentary.*

A tuple has one complex formal substitution with zero constant and nonzero linear coefficient and a unit multiplier per residue. In a product xy the substitution is Fᵧ composed with Fₓ, and the multiplier in residue r is Aₓ,ᵣ times Aᵧ,ᵣ composed with Fₓ.

**Theorem 1.2 (Simultaneous diagonalization).**

Lean statement: `D5/S3/Combinatorics/Riordan/Exponential/Coordinates.exists_conjugator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Riordan/Exponential/Coordinates.exists_conjugator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Tian-Xiao He (2026). *Exponential Double and Multiple Riordan Arrays as Fiber Products*. DOI: [10.48550/arXiv.2611.17748](https://doi.org/10.48550/arXiv.2611.17748). URL: <https://arxiv.org/abs/2611.17748v1>.

*Commentary.*

One coordinate tuple built from the finite averages intertwines all elements of a finite group representation with their linear substitutions and constant multipliers. It is invertible because its substitution slope and multiplier constants are all one.

## References

- Truth anchor: `D5/S3/Combinatorics/Riordan/Exponential/Coordinates.Coordinates`
- Truth anchor: `D5/S3/Combinatorics/Riordan/Exponential/Coordinates.exists_conjugator`
- Dependency: [D5/S3/Combinatorics/Riordan/Exponential/Averaging](Averaging.md)
