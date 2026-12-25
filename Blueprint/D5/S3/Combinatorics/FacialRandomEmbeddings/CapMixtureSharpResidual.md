# Sharp third moment and exact capped-sector margins

## Abstract

Sharp third moment and exact capped-sector margins

**Theorem 1.1 (The cubic separator is nonnegative for all nonnegative weighted moments).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.separator`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.separator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite index type and nonnegative weights and states, the exact expression M3 − 2l M2 + l² M1 equals the sum of the nonnegative terms w x (x−l)². This is a universal finite moment inequality, not restricted to block-OR states.

**Theorem 1.2 (The first and second moments force a sharp lower bound on the third).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.third_lower_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.third_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonnegative weights and states and positive first moment, choosing l=M2/M1 gives M2²/M1 ≤ M3. No normalization or upper bound on the states is required for this lower inequality.

**Theorem 1.3 (Two atoms attain the sharp third moment at compatible first two moments).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.two_point_attains`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.two_point_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive first moment a and a² ≤ b ≤ a, the explicit two-atom law on zero and b/a has third moment b²/a. The source uses the retained CapMixtureSeparation moment definition.

**Theorem 1.4 (The single-site event margin has an exact rational form).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.original_cap_margin_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.original_cap_margin_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For m ≥ 3, the normalized one- and two-cap event weights give exactly 729 divided by 64m(m−1)(m+2)(8m+1). This is the literal finite-sector arithmetic margin, not the stronger block margin.

**Theorem 1.5 (The mass outside the all-zero cap string has an exact rational form).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.zero_coin_error`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.zero_coin_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal mass outside the zero string equals 207 divided by 64(m+2). It gives the matching upper order for the stipulated capped-sector law; no full physical sampler attachment or Borel-mixture proof is asserted.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.original_cap_margin_exact`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.separator`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.third_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.two_point_attains`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSharpResidual.zero_coin_error`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/CapMixtureSeparation](CapMixtureSeparation.md)
