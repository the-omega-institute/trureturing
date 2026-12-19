# A triangular obstruction to compact moduli

## Abstract

A positive weakly continuous scalar series gives a rank-one counterexample.

**Definition 1.1 (Weak-to-strong continuity).**

Lean statement: `D5/S3/Analysis/CompactModulus/Obstruction.WeakToStrong`

*Formalization.* `D5/S3/Analysis/CompactModulus/Obstruction.WeakToStrong` (`✓ std3`).

*Citation.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

The operator sends every weakly convergent sequence to a sequence converging in the norm of the dual to the image of the weak limit.

**Definition 1.2 (Compact seminorm).**

Lean statement: `D5/S3/Analysis/CompactModulus/Obstruction.IsCompactSeminorm`

*Formalization.* `D5/S3/Analysis/CompactModulus/Obstruction.IsCompactSeminorm` (`✓ std3`).

*Citation.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

A seminorm bounded by a nonnegative multiple of the norm is compact when every norm-bounded sequence has a subsequence that is Cauchy in the seminorm.

**Definition 1.3 (Modulus of continuity).**

Lean statement: `D5/S3/Analysis/CompactModulus/Obstruction.IsModulus`

*Formalization.* `D5/S3/Analysis/CompactModulus/Obstruction.IsModulus` (`✓ std3`).

*Citation.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

A modulus is finite, nonnegative and nondecreasing, vanishes at zero, and has right limit zero there.

**Definition 1.4 (Extended dual seminorm).**

Lean statement: `D5/S3/Analysis/CompactModulus/Obstruction.dualSeminorm`

*Formalization.* `D5/S3/Analysis/CompactModulus/Obstruction.dualSeminorm` (`✓ std3`).

*Citation.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

Take the supremum of the evaluations of the functional on the seminorm unit ball. Zero belongs to the ball, so this supremum also equals the supremum of the nonnegative parts of those evaluations.

**Definition 1.5 (Compact modulus of continuity).**

Lean statement: `D5/S3/Analysis/CompactModulus/Obstruction.HasCompactModulus`

*Formalization.* `D5/S3/Analysis/CompactModulus/Obstruction.HasCompactModulus` (`✓ std3`).

*Citation.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

Use one compact seminorm on the space. For each positive radius, the associated modulus evaluated at the seminorm of the input difference bounds the extended dual seminorm of the output difference for every pair in the closed ball.

**Theorem 1.6 (Pointwise form of the dual estimate).**

Lean statement: `D5/S3/Analysis/CompactModulus/Obstruction.dualSeminorm_le_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/CompactModulus/Obstruction.dualSeminorm_le_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

A finite extended dual bound is equivalent to bounding the absolute value of every evaluation by that bound times the seminorm. For continuous seminorms the forward bound is Kasyanov’s Lemma 2.4(a). The Lean finite-cap equivalence works for arbitrary seminorms. For the forward implication, use both signs of the test vector. Divide the vector by its seminorm plus a positive number and then let the added number tend to zero. This also proves the estimate on the kernel of the seminorm. The converse follows by taking the supremum on the unit ball.

**Definition 1.7 (The scalar denominator).**

Lean statement: `D5/S3/Analysis/CompactModulus/Obstruction.weakDenominator`

*Formalization.* `D5/S3/Analysis/CompactModulus/Obstruction.weakDenominator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

Add the absolute value of the detecting functional to a geometric series of clipped ramps. The ramp is min(1, max(0, 2t/δ − 1)), and the summand at j is the complement of this ramp evaluated at the jth functional, weighted by 2 to the power −(j+1).

**Definition 1.8 (The rank-one operator).**

Lean statement: `D5/S3/Analysis/CompactModulus/Obstruction.rankOne`

*Formalization.* `D5/S3/Analysis/CompactModulus/Obstruction.rankOne` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

Multiply the first functional, normalized to have value one on the first test vector, by the reciprocal of the denominator minus one.

**Definition 1.9 (The estimate on the closed unit ball).**

Lean statement: `D5/S3/Analysis/CompactModulus/Obstruction.HasUnitBallEstimate`

*Formalization.* `D5/S3/Analysis/CompactModulus/Obstruction.HasUnitBallEstimate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

On the closed unit ball, retain the norm bound on the seminorm, the finite nonnegative nondecreasing bound and the extended dual estimate.

**Theorem 1.10 (Triangular pairings violate the unit-ball estimate).**

Lean statement: `D5/S3/Analysis/CompactModulus/Obstruction.triangular_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/CompactModulus/Obstruction.triangular_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Acknowledgement.* Pedro J. Paúl (1989). *New applications of Pták’s extension theorem to weak compactness*. DOI: [10.21136/CMJ.1989.102316](https://doi.org/10.21136/CMJ.1989.102316). URL: <https://dml.cz/dmlcz/102316>.

*Commentary.*

On each test vector the detecting functional vanishes, the first m+1 coordinates are at least δ, and every later coordinate is zero. Every point where the detecting functional vanishes has a coordinate below δ. The denominator is therefore everywhere positive, is one at zero, and equals 2 to the power −(m+1) on test vector m.

Paúl’s Proposition on page 457 uses the reciprocal of a uniformly convergent series of nonnegative weakly continuous functions. Here geometric majorization gives uniform convergence. Each summand is continuous for the weak topology, so the reciprocal and the resulting operator are weakly continuous into the dual norm topology. The operator is zero at zero, and evaluation of its value on test vector m against the first test vector gives 2 to the power m+1 minus one.

The norm bound on the seminorm and monotonicity of the modulus would bound that evaluation by a fixed multiple of the seminorm of the first test vector. The computed evaluations diverge, which refutes the estimate.

**Definition 1.11 (The universal compact-modulus property).**

Lean statement: `D5/S3/Analysis/CompactModulus/Obstruction.UniversalCompactModulus`

*Formalization.* `D5/S3/Analysis/CompactModulus/Obstruction.UniversalCompactModulus` (`✓ std3`).

*Citation.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

Every sequentially weak-to-norm continuous map into the continuous dual has a compact modulus in the sense of Definition 2.9.

**Theorem 1.12 (Failure of the universal property).**

Lean statement: `D5/S3/Analysis/CompactModulus/Obstruction.not_universal_of_no_unit_ball_estimate`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/CompactModulus/Obstruction.not_universal_of_no_unit_ball_estimate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pavlo O. Kasyanov (2026). *Compact moduli of continuity and semibounded variation of nonlinear operators*. DOI: [10.48550/arXiv.2612.25675](https://doi.org/10.48550/arXiv.2612.25675). URL: <https://arxiv.org/html/2612.25675v1#Thmproblem1>.

*Commentary.*

A weak-to-strong operator violating the radius-one estimate refutes the universal property, since every compact modulus supplies that estimate.

## References

- Truth anchor: `D5/S3/Analysis/CompactModulus/Obstruction.HasCompactModulus`
- Truth anchor: `D5/S3/Analysis/CompactModulus/Obstruction.HasUnitBallEstimate`
- Truth anchor: `D5/S3/Analysis/CompactModulus/Obstruction.IsCompactSeminorm`
- Truth anchor: `D5/S3/Analysis/CompactModulus/Obstruction.IsModulus`
- Truth anchor: `D5/S3/Analysis/CompactModulus/Obstruction.UniversalCompactModulus`
- Truth anchor: `D5/S3/Analysis/CompactModulus/Obstruction.WeakToStrong`
- Truth anchor: `D5/S3/Analysis/CompactModulus/Obstruction.dualSeminorm`
- Truth anchor: `D5/S3/Analysis/CompactModulus/Obstruction.dualSeminorm_le_iff`
- Truth anchor: `D5/S3/Analysis/CompactModulus/Obstruction.not_universal_of_no_unit_ball_estimate`
- Truth anchor: `D5/S3/Analysis/CompactModulus/Obstruction.rankOne`
- Truth anchor: `D5/S3/Analysis/CompactModulus/Obstruction.triangular_obstruction`
- Truth anchor: `D5/S3/Analysis/CompactModulus/Obstruction.weakDenominator`
