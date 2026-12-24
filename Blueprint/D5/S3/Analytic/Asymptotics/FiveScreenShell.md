# Sharp recovery of a centered optical impulse

## Abstract

Five optical screens have a sharp minimax error for a centered impulse.

**Theorem 1.1 (Different optical impulses can yield the same five noisy readings).**

Lean statement: `D5/S3/Analytic/Asymptotics/FiveScreenShell.five_screen_shell_minimax`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/FiveScreenShell.five_screen_shell_minimax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Five equally spaced screens measure a trace with a centered kink, a cubic polynomial background, an absolute cubic term and a quartic term. Positive spacing h is required to define the normalized screen difference.

The signed difference cancels the cubic polynomial. If the absolute cubic and quartic coefficients are F/12 and Q/24, their contributions are −Fh²/3 and −Qh³/2. Under the bounds |F|≤D, |Q|≤M and screen error δ, the worst possible jump error is Dh²/3 + Mh³/2 + 8δ/h.

Two explicitly constructed traces give all-zero noisy readings. Their jumps are opposite and differ by twice the error bound. Every estimator therefore has at least the stated worst-case error.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/FiveScreenShell.five_screen_shell_minimax`
