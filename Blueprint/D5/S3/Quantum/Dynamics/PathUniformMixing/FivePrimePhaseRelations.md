# Finite characters of the intersection phase space

## Abstract

Fill the private pivots with negative sums of the independent residues in their rows and columns. For each natural b, L denotes the integral row and column lattice, B the row labels, W the total absolute exponent, U the augmentation, and R the row incidence vector.

**Theorem 1.1 (Character mean on the product-one space).**

$$W\left(v\right) \leq 10 \Rightarrow E\left(chi_{v}, fill\left(x\right)\right) = 1_{v \in L}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseRelations.average_filled_character` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The slots consist of b row pivots, two column pivots, and two free positions at each intersection. Each free coefficient after filling the pivots is v(cell) − v(row pivot) − v(column pivot). Its absolute value is at most the total weight of v. At weight at most ten it vanishes modulo eleven exactly when it vanishes as an integer.

The additive character of the pairing with the free residues has mean one when all the reduced coefficients vanish. Otherwise a draw supported on one nonzero coefficient detects a nontrivial character, whose uniform sum is zero. Vanishing of the reduced coefficients reconstructs the row and column lattice from the private pivots.

**Theorem 1.2 (Low-weight row and column relations).**

$$6 \leq b \land v \in L \land W\left(v\right) \leq 10 \Rightarrow ((U\left(v\right) = 0 \Rightarrow (v = 0 \lor (\exists a,s \in B, a \neq s \land v = R\left(a\right) - R\left(s\right)))) \land U\left(v\right) \neq 2 \land (W\left(v\right) \leq 4 \Rightarrow v = 0))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseRelations.short_relations` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write c and d for the column coefficients and r for the row coefficients. The weight is |c| + |d| plus the sum of |r| + 2|r+c| + 2|r+d| over the rows. The augmentation is five times the sum of the row coefficients plus (2b+1)(c+d).

Unequal column coefficients force weight at least 2b+1. Equal coefficients t give the lower bound (b+2)|t| plus three times the sum of |r+t|. When t is nonzero and the weight is at most ten, |t| is one and every row coefficient equals −t. The augmentation is then (2−b)t, with magnitude at least four.

When the columns vanish, the weight and augmentation are multiples of five. A nonzero balanced relation of weight at most ten has one row coefficient 1 and a different row coefficient −1. A nonzero relation has weight at least five.

**Theorem 1.3 (Character mean on the full finite torus).**

$$W\left(v\right) \leq 10 \Rightarrow E\left(chi_{v}, x\right) = 1_{v = 0}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseRelations.average_independent_character` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Before filling any pivots, a weight-at-most-ten character has mean one for the zero exponent and zero for every other exponent. Each coordinate coefficient has magnitude at most ten, so a nonzero coefficient survives reduction modulo eleven.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseRelations.average_filled_character`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseRelations.average_independent_character`
- Truth anchor: `D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseRelations.short_relations`
- Dependency: [D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedPhaseLaw](StretchedPhaseLaw.md)
