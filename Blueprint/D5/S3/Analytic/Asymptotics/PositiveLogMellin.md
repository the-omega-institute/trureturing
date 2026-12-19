# Mellin transform of the positive-ray logarithm

## Abstract

The positive-ray logarithmic profile has a Mellin transform on the open unit strip.

**Theorem 1.1 (Absolute convergence and the sine formula).**

$$\begin{aligned}\forall a: \mathbb{R}, s: \mathbb{C};\\{}0 < a \land 0 < \Re\left(s\right) < 1 \Rightarrow\\{}\operatorname{HasMellin}\left((u \mapsto \log\left(1 + \frac{a}{u}\right)), s, \frac{\pi a^{s}}{s\sin\left(\pi s\right)}\right).\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Asymptotics/PositiveLogMellin.hasMellin_log_one_add_div` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive real scale a, use the complex cast of the real profile log(1 + a/u) on u > 0. HasMellin asserts both absolute convergence of the weighted integral and its stated value.

At unit scale the profile grows at most logarithmically at zero and decays as the reciprocal of u at infinity. These bounds give integrability for real parts strictly between zero and one, and the boundary terms vanish in integration by parts.

The resulting reciprocal kernel becomes the beta integral under v = u/(1 + u). Gamma reflection gives the sine denominator, and positive dilation supplies the complex power of a.

## References

- Truth anchor: `D5/S3/Analytic/Asymptotics/PositiveLogMellin.hasMellin_log_one_add_div`
