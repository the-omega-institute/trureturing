# Hardness of explicitly encoded 3-SAT

## Abstract

Hardness of explicitly encoded 3-SAT.

**Theorem 1.1 (threeSAT_np_hard).**

Lean statement: `D5/S0/Computability/BinaryMachine/NPCompleteness.threeSAT_np_hard`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/BinaryMachine/NPCompleteness.threeSAT_np_hard` (`✓ std3`). ∎

*Citation.* RBarish-UTokyo (2026). *NPCompleteness-Lean4 finite binary machines and 3-SAT hardness*. URL: <https://github.com/RBarish-UTokyo/NPCompleteness-Lean4/tree/3e603e795b44fedcf7d6dd65b7d1e30547ead925>.

*Commentary.*

Every language in NP in the binary tape model reduces to encoded signed CNF with at most three literals per clause. The reduction emits a computation tableau and then converts its clauses to 3-CNF.

## References

- Truth anchor: `D5/S0/Computability/BinaryMachine/NPCompleteness.threeSAT_np_hard`
- Dependency: [D5/S0/Computability/BinaryMachine/Reductions](Reductions.md)
