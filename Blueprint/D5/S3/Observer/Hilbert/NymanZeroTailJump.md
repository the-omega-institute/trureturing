# Nyman jump energy at zero tail moment

## Abstract

The squared synthesis norm controls the complete divisor-jump energy for balanced coefficients.

**Theorem 1.1 (The complete jump-energy bound).**

Lean statement: `D5/S3/Observer/Hilbert/NymanZeroTailJump.zero_tail_jump_energy`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanZeroTailJump.zero_tail_jump_energy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Michel Balazard (2018). *An arithmetical function related to Báez-Duarte's criterion for the Riemann hypothesis*. URL: <https://arxiv.org/abs/1812.04309v1>.

*Commentary.*

Let N be a natural number and let c have complex coordinates indexed by the integers from 1 to N. Suppose that the sum of c_k/k is zero. Write J_j for the sum of c_k over the indices that divide j. The series of |J_j/j|^2 over all positive j is summable, and its sum is bounded by four times the squared positive-half-line synthesis norm.

In the reciprocal variable, the zero tail moment gives a staircase with step values -B_j, where B_j is the sum of c_k times floor(j/k). The cell weight is 1/(j(j+1)) for j at least one. The cell from zero to one contributes zero. Summing the cell integrals yields the exact synthesis energy.

The jumps are adjacent differences of the B_j. Twice the sum of the adjacent cell energies minus the j-th squared weighted jump equals the squared norm of (j-1) B_j + (j+1) B_(j-1) divided by j^2 (j^2-1) for j at least two. The squared modulus of the first jump equals twice the first positive cell energy. Summing the two shifted cell-energy series gives the factor four.

**Theorem 1.2 (The Gram bound for zero-tail residuals).**

Lean statement: `D5/S3/Observer/Hilbert/NymanZeroTailJump.zero_tail_weighted_gram_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Hilbert/NymanZeroTailJump.zero_tail_weighted_gram_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Michel Balazard (2018). *An arithmetical function related to Báez-Duarte's criterion for the Riemann hypothesis*. URL: <https://arxiv.org/abs/1812.04309v1>.

*Commentary.*

For the same balanced coefficients, the sum of |c_k/k|^2 from k = 1 through N is at most four times H_N^2 times the squared synthesis norm, where H_N is the harmonic sum through N.

The weighted finite jumps are the first N terms of the jump sequence. Their squared norm is bounded by the complete jump energy. Weighted Möbius inversion controls the coefficient norm by H_N times the finite jump norm. This estimate applies to the difference of two coefficient vectors with the same tail moment.

## References

- Truth anchor: `D5/S3/Observer/Hilbert/NymanZeroTailJump.zero_tail_jump_energy`
- Truth anchor: `D5/S3/Observer/Hilbert/NymanZeroTailJump.zero_tail_weighted_gram_lower`
- Dependency: [D5/S3/Observer/Hilbert/NymanGramLower](NymanGramLower.md)
- Dependency: [D5/S3/Observer/Hilbert/NymanTailCentering](NymanTailCentering.md)
