# Binary suffix outputs on the lifted residue blocks

## Abstract

The common kernel of the binary suffix outputs has dimension r - 1.

**Definition 1.1 (The full suffix-output map).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/SuffixOutput.outputMap`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/SuffixOutput.outputMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

Apply the bit actions in the order given by the suffix and read the resulting first coordinate. The map records this reading for every word, including the empty word.

**Theorem 1.2 (Nullity of the suffix-output map).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/SuffixOutput.finrank_ker_outputMap`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/SuffixOutput.finrank_ker_outputMap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

Write L and R for the bit operators on the lifted state space. The operator L² − L leaves only the vertical C-block coordinates derived from the original C first coordinates. First-return observations at the distinct periods r − j + 1 recover those coordinates in triangular order. After subtracting the paired B contributions, right-step arrivals recover both coordinates of every A block and the remaining C coordinates.

The common kernel consists of sums of cᵢ times Bᵢ(1,2) − Cᵢ₊₁(0,2), with the sum of the cᵢ equal to zero. Each paired vector is fixed by L, sent to zero by R, and read as one by the empty suffix. Its B coordinate recovers its coefficient. For r ≥ 1 the sum-zero condition leaves dimension r − 1, including zero at r = 1.

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/SuffixOutput.finrank_ker_outputMap`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/SuffixOutput.outputMap`
- Dependency: [D5/S1/Recurrence/DingDualIndicator/ResidueModel](ResidueModel.md)
