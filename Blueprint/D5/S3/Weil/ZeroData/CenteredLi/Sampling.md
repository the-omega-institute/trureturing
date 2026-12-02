# Integer samples from continuous packet energy

## Abstract

Integer sampling of differentiable packets is controlled by their continuous energy.

**Theorem 1.1 (A sampling estimate on the complete interval).**

Lean statement: `D5/S3/Weil/ZeroData/CenteredLi/Sampling.discrete_sampling`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZeroData/CenteredLi/Sampling.discrete_sampling` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let f and fprime map the real line to the complex numbers. Assume that both are continuous and that f has derivative fprime at every real point. For every natural N, sum_(0<=n<N) |f(n)|^2 is at most twice the integral from zero to N of |f(t)|^2+|fprime(t)|^2. No frequency separation is assumed, and N=0 is included.

## References

- Truth anchor: `D5/S3/Weil/ZeroData/CenteredLi/Sampling.discrete_sampling`
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Core](Core.md)
