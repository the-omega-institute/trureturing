# An Arsonist strategy for dimensions at least seven

## Abstract

With persistent eligibility and capacity at least two, the Arsonist wins by round n minus one whenever the cube dimension n is at least seven.

**Theorem 1.1 (Uniform upper bound at capacity at least two).**

Lean statement: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningUpper.fixed_k_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningUpper.fixed_k_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura (2025). *Between Burning and Cooling: Liminal Burning on Graphs*. DOI: [10.1016/j.disc.2026.115198](https://doi.org/10.1016/j.disc.2026.115198). URL: <https://arxiv.org/pdf/2505.10727v1>.

*Commentary.*

Translate the first ignition to the empty set. The remaining possible survivors are controlled by the top ranks of the Boolean cube. The proof tracks the Hamming balls grown by earlier ignitions and uses distance inequalities on the eligible sources. At the penultimate decision, at most one eligible candidate can delay completion under the active history constraints, so the Saboteur cannot force that candidate when two fresh vertices are required.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningUpper.fixed_k_upper`
- Dependency: [D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning](LiminalBurning.md)
