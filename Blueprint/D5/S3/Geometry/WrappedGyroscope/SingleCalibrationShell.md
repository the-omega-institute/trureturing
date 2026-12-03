# A mirror limit on each rational phase shell

## Abstract

Can one rational-shell phase reading be exact and still have an unstable inverse everywhere?

Fix a positive rational N and a rational spin (a,b) with a²+b²=N. Its normalized fourth phase is (X,Y), obtained by dividing the real and imaginary parts of (a+ib)⁴ by N². Its direction records the original spin angle modulo π/2. The calibrated scalar measurement gives Y. Write E for the subset of the real line consisting of the values of Y attained on this same shell. The topology on E is the usual real subspace topology. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7323116393

For the chosen input (a,b), let L assert the existence of a sequence of rational pairs (Aₖ,Bₖ) with Aₖ²+Bₖ²=N for every k, whose measured components tend to Y and whose horizontal components tend to −X.

**Theorem 1.1 (Shell points approaching the reflected phase).**

$$X \neq 0 \land L$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/SingleCalibrationShell.mirror_sequence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose rational half-angle tangents tending to √2−1. Their rational Cayley rotations approach (1/√2,1/√2). Multiplying each rotation by a−ib produces the required shell sequence. Its limiting fourth power is the negative conjugate of the original fourth power. Thus its separation in the horizontal coordinate tends to 2|X|.

If two fourth phases in this shell were reflections of one another, the product of the original two spins divided by N would be a rational unit spin whose fourth power is −1. Its coordinates would have equal squares summing to one, contradicting irrationality of √2. This also proves X is nonzero by taking both spins equal.

For each positive rational N, let D mean that a function on the real line maps every attained reading Y to its corresponding X. Let U mean that for every such function and every Y in E, the function is discontinuous at Y relative to E. If N has an empty rational shell, any function satisfies the decoding condition, and the assertion about points of E holds vacuously.

**Theorem 1.2 (Every exact decoder is discontinuous at each attained reading).**

$$D \land U$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/SingleCalibrationShell.inverse_discontinuous` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two phases on the unit circle with the same Y can differ only in the sign of X. Exclusion of the reflected phase gives uniqueness on E. Choosing one representative at each attained value defines an exact decoder.

On the sequence in the first theorem, continuity would force the decoded horizontal coordinates to tend to X. They tend to −X, and X is nonzero. Values assigned outside E play no role. The fourth-phase vector is recovered by pairing the decoded X with the measured Y.

## References

- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/SingleCalibrationShell.inverse_discontinuous`
- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/SingleCalibrationShell.mirror_sequence`
- Dependency: [D5/S3/Geometry/WrappedGyroscope/CayleySharedLegGap](CayleySharedLegGap.md)
