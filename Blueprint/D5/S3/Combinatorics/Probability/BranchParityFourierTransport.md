# Exact branch parity transport and total variation

## Abstract

BranchParityFourierTransport

**Theorem 1.1 (Coordinate transport involution).**

Lean statement: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.transport_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.transport_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coordinate-dependent increment translation is its own inverse.

**Theorem 1.2 (Observation cut parity).**

Lean statement: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.transport_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.transport_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The parity of the translated label is its original parity plus the sum over all observation cut coordinates.

**Theorem 1.3 (Observation cut character).**

Lean statement: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.transport_character`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.transport_character` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The binary parity character factors over coordinate-dependent cut masks.

**Theorem 1.4 (Variable mask Fourier factorization).**

Lean statement: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.variable_mask_fourier`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.variable_mask_fourier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact finite independent increment character sums factor with a separate mask at each edge.

**Theorem 1.5 (Literal root and increment likelihood).**

Lean statement: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_likelihood_literal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_likelihood_literal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full label observation likelihood equals the literal sum over root and increment assignments.

**Theorem 1.6 (Exact Fourier branch likelihood).**

Lean statement: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_likelihood_fourier`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_likelihood_fourier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal likelihood separates a mass product and signed observation cut character product, for arbitrary coordinate path incidence sets.

**Theorem 1.7 (Flag likelihood with heterogeneous masks).**

Lean statement: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_flag_fourier`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_flag_fourier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact likelihood retains both branches of each actual agreement flag.

**Theorem 1.8 (Fixed-flag total variation contribution).**

Lean statement: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_fixed_flag_tv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_fixed_flag_tv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing over combined labels at each flag vector yields the absolute product of cut characters.

**Theorem 1.9 (Full branch total variation).**

Lean statement: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_tv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_tv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Summing all retained flags factors total variation as the product of local absolute character sums.

**Theorem 1.10 (Exact all-cut observation law).**

Lean statement: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_all_cut_tv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_all_cut_tv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The total variation factor is one on empty or full cuts. On every nontrivial cut it is twice the success mass when the mask contains the cut or its complement, and zero otherwise. This is the independent increment observation model, not a claim about correlated chord flags.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_all_cut_tv`
- Truth anchor: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_fixed_flag_tv`
- Truth anchor: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_flag_fourier`
- Truth anchor: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_likelihood_fourier`
- Truth anchor: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_likelihood_literal`
- Truth anchor: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.branch_tv`
- Truth anchor: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.transport_character`
- Truth anchor: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.transport_involutive`
- Truth anchor: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.transport_parity`
- Truth anchor: `D5/S3/Combinatorics/Probability/BranchParityFourierTransport.variable_mask_fourier`
- Dependency: [D5/S3/Combinatorics/Probability/PathParityFourierTransport](PathParityFourierTransport.md)
