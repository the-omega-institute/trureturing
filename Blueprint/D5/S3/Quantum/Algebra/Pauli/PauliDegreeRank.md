# The sharp Pauli degree–rank bound

## Abstract

The Pauli degree bounds the rank of any nonzero complex qubit operator, with exact equality examples.

Use the actual I, X, Y, Z matrices, with Y(0,1)=-i and Y(1,0)=i. A Pauli label on n qubits is a function Fin n to Fin 4. Its weight counts nonidentity factors. An operator has degree at most d if it is a complex linear combination of labels of weight at most d. No Hermitian, positivity or trace assumption is imposed.

**Theorem 1.1 (A nonzero degree-d operator has rank at least two to the n minus d).**

$$\forall n \in \mathrm{Nat},\; \forall d \in \mathrm{Nat},\; \forall M \in \operatorname{RegisterMatrix}\left(n\right),\; (\operatorname{HasDegree}\left(d, M\right)) \Rightarrow ((\neg M = 0) \Rightarrow (2^{n - d} \le \operatorname{rank}\left(M\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Pauli/PauliDegreeRank.rank_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound is 2^(n-d), with natural subtraction. It includes n=0, d=0 and d greater than n. The induction splits off the first qubit. A nonzero off-diagonal block has one lower degree and already supplies the rank bound. When both off-diagonal blocks vanish, the ranks of the two diagonal blocks add. Their difference controls the lower-degree Z slice when one diagonal block vanishes; otherwise the two inductive bounds add.

**Theorem 1.2 (The bound is attained at every degree from zero to n).**

$$\forall n \in \mathrm{Nat},\; \forall d \in \mathrm{Nat},\; (d \le n) \Rightarrow (\exists M \in \operatorname{RegisterMatrix}\left(n\right),\; (\operatorname{HasDegree}\left(d, M\right)) \land \left((\neg M = 0) \land (\operatorname{rank}\left(M\right) = 2^{n - d})\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Algebra/Pauli/PauliDegreeRank.exists_sharp_degree_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with identity factors and attach a rank-one coordinate projector (I+Z)/2 on each of d selected qubits. Each attachment raises the degree cutoff by one and preserves rank while doubling the ambient dimension. The resulting nonzero operator has rank exactly 2^(n-d). This is sharpness for the full complex operator class.

This algebraic result is an input to the Pauli UDP/UDA tomography question. It does not prove the universal implication from pure-state uniqueness among pure states to uniqueness among all states, and it constructs no pure-versus-mixed counterexample.

## References

- Truth anchor: `D5/S3/Quantum/Algebra/Pauli/PauliDegreeRank.exists_sharp_degree_rank`
- Truth anchor: `D5/S3/Quantum/Algebra/Pauli/PauliDegreeRank.rank_lower_bound`
- Dependency: [D5/S3/Quantum/Information/Pauli/PauliMatrix](../../Information/Pauli/PauliMatrix.md)
