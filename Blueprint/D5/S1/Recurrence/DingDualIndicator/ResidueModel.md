# Reachable residue blocks for the dual indicator recurrence

## Abstract

Reachable rational residue blocks have dimension r^2 + 4r + 2.

**Definition 1.1 (The natural-valued sequence).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ResidueModel.b`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/ResidueModel.b` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

Start at b(0) = 0 and b(1) = 1. An even index reads the half-index. The odd term at 2n+1 is 2b(n) when 2^r does not divide b(n), and b(n) + b(n+1) otherwise. The integer recurrence is proved for this construction in the rank module.

**Definition 1.2 (The lifted pair space).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ResidueModel.StateSpace`

*Formalization.* `D5/S1/Recurrence/DingDualIndicator/ResidueModel.StateSpace` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

A state is a finite sum of rational consecutive-pair coordinates, with one summand per residue block modulo 2^r. Put pⱼ = 2^j mod 2^r, so pᵣ = 0. The Cⱼ blocks have residues (0,pⱼ) for 0 ≤ j ≤ r. The Aᵢⱼ blocks have residues (pᵢ,pⱼ) for 0 ≤ j ≤ i < r. The Bᵢ blocks have residues (pᵢ,pᵢ₊₁) for 0 ≤ i < r and satisfy the exact relation y = 2x. The other summands are full planes. The two bit actions respect the block transitions and the readout is the sum of first coordinates.

**Theorem 1.3 (Actual consecutive pairs span the direct sum).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ResidueModel.span_liftedState`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ResidueModel.span_liftedState` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

For r ≥ 1 the initial pair (0,1) and closure under the two bit actions place each actual pair in a unique block. Explicit binary indices give two linearly independent pairs in each plane block and a nonzero pair on each B line. The plane construction includes Cᵣ, the block with both residues zero. The lifted actual pairs therefore span the whole state space.

**Theorem 1.4 (Dimension of the lifted pair space).**

Lean statement: `D5/S1/Recurrence/DingDualIndicator/ResidueModel.finrank_stateSpace`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/DingDualIndicator/ResidueModel.finrank_stateSpace` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yubo Ding (2026). *Structure, Complexity, and Sharp Boundaries of Meta-Automatic and Meta-Regular Sequences*. URL: <https://arxiv.org/abs/2612.17056v1>.

*Commentary.*

The summands consist of r(r+1)/2 A planes, r+1 C planes and r B lines, giving r² + 4r + 2 rational dimensions. The suffix-output kernel accounts for the difference between this dimension and the full 2-kernel rank.

## References

- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ResidueModel.StateSpace`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ResidueModel.b`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ResidueModel.finrank_stateSpace`
- Truth anchor: `D5/S1/Recurrence/DingDualIndicator/ResidueModel.span_liftedState`
