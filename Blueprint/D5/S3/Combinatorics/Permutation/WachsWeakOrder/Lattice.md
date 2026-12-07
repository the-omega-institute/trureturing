# The lattice of odd Wachs permutations

## Abstract

The lattice of odd Wachs permutations

**Theorem 1.1 (Greatest Wachs lower bounds).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/Lattice.exists_leftWeak_meet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/WachsWeakOrder/Lattice.exists_leftWeak_meet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

Choose a Wachs common lower bound with maximum inversion count. Its join with any other common lower bound stays below both inputs. Maximality makes that join equal to the chosen lower bound.

**Definition 1.2 (The induced order is a lattice).**

Lean statement: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/Lattice.oddWachsLattice`

*Formalization.* `D5/S3/Combinatorics/Permutation/WachsWeakOrder/Lattice.oddWachsLattice` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Francesco Brenti and Paolo Sentinelli (2022). *Wachs permutations, Bruhat order and weak order*. URL: <https://arxiv.org/abs/2212.04932v1>.

*Commentary.*

The lattice order compares positions by inversion inclusion on the Wachs subtype.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/Lattice.exists_leftWeak_meet`
- Truth anchor: `D5/S3/Combinatorics/Permutation/WachsWeakOrder/Lattice.oddWachsLattice`
- Dependency: [D5/S3/Combinatorics/Permutation/WachsWeakOrder/Join](Join.md)
- Dependency: [D5/S3/Combinatorics/Permutation/WachsWeakOrder/WeakLength](WeakLength.md)
