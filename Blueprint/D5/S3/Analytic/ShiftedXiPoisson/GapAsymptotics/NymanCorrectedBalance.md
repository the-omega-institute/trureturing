# Stability of the corrected three-node Nyman balance

## Abstract

Stability of the corrected three-node Nyman balance

**Theorem 1.1 (The rescaled correction has uniform bounds).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.bounded_rescaledGapCorrection`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.bounded_rescaledGapCorrection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix k, c = (2(k+1))^(1/(k+2)), and a correction U(p,q,a) bounded and uniformly Lipschitz in a on [1/2,3/2] when |p|, |q| ≤ 1. For 0 ≤ λ ≤ 1 with λ(3c/2) ≤ 1/2, the rescaled correction g(y) = y^(k+2) U(p,q,1−λ y) is bounded and uniformly Lipschitz on [c/2,3c/2].

**Theorem 1.2 (Ordered shrinking gaps satisfy the correction bounds).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.eventually_uniform_rescaledGapCorrection`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.eventually_uniform_rescaledGapCorrection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let t tend to zero from the right with q(t) tending to zero and eventually 0 < p(t) < q(t). Take λ = (pq(p+q))^(1/(k+2)). The uniform bounds for g hold eventually over the entire band.

**Theorem 1.3 (The corrected balance increases on the band).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.corrected_gap_balance_on_band`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.corrected_gap_balance_on_band` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the ordered gap-path and bounded Lipschitz correction hypotheses, add N g to the two-term rescaled balance, with N = pq(p+q). The result is eventually continuous and strictly increasing on [c/2,3c/2]. Its value at each fixed y in the band tends to 2y^(k+2)−4(k+1).

**Theorem 1.4 (The corrected balance has one root on the band).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.eventually_unique_corrected_gap_root`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.eventually_unique_corrected_gap_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With the same hypotheses, opposite endpoint signs give a root in (c/2,3c/2). Strict increase makes it unique on [c/2,3c/2].

**Theorem 1.5 (The corrected roots retain the leading scale).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.corrected_gap_root_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.corrected_gap_root_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any eventual family of corrected roots w in the closed band tends to c. The limiting signs at fixed test points on either side of c localize the root.

**Theorem 1.6 (The balance limit determines the displacement limit).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.corrected_gap_displacement`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.corrected_gap_displacement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same hypotheses, let y tend to c and let w eventually be a root on the closed band. If the corrected balance at y divided by a scale s tends to v, then (y−w)/s tends to v divided by 2(k+2)c^(k+1). The mean-value secant of the two-term balance has this positive limit, and the correction changes it by a quantity tending to zero.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.bounded_rescaledGapCorrection`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.corrected_gap_balance_on_band`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.corrected_gap_displacement`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.corrected_gap_root_tendsto`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.eventually_uniform_rescaledGapCorrection`
- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/GapAsymptotics/NymanCorrectedBalance.eventually_unique_corrected_gap_root`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/NymanTruncatedBalanceDisplacement](../NymanTruncatedBalanceDisplacement.md)
