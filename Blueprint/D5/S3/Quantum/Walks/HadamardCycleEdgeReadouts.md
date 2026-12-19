# Hadamard cycle edge readouts through the first collision

## Abstract

Exact inversion of two mirror probability differences on a finite Hadamard cycle.

Donkersloot, Sondenheimer and Sperling supply the localized circle model. The mirror-balance criterion and scalar response identity are proved in SymmetricCoinWalkEntanglementEquality. The edge rows, inverse and four-site refutation are derived here by tracking signed paths and summing their amplitudes at equal endpoints.

**Definition 1.1 (Period of the right count).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.collisionPeriod`

*Formalization.* `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.collisionPeriod` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

On a cycle of positive size p, the additive order of 2 is d = p/gcd(p,2).

**Definition 1.2 (Position at a given right count).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.edgePosition`

*Formalization.* `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.edgePosition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

A path of length n with r right shifts ends at −n + 2r modulo p. The two sampled sites x₀ and x₁ correspond to r = 0 and r = 1.

**Definition 1.3 (Mirror probability difference).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.mirrorDifference`

*Formalization.* `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.mirrorDifference` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

At each sampled site x, subtract the probability in mode (1,−x) from the probability in mode (0,x). For a coin (c₀,c₁), the two real Bloch coordinates are Z = |c₀|²−|c₁|² and X = 2 Re(conj(c₀)c₁). If the real basis amplitudes at (0,x) are (a,b), the amplitude there is a c₀ + b c₁ and the reflected amplitude at (1,−x) is (−1)ⁿ(−b c₀ + a c₁). The difference of their squared moduli is (a²−b²)Z + 2abX. Write Δ₀ and Δ₁ for these differences at x₀ and x₁.

**Theorem 1.4 (Amplitude rows before collision).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.amplitude_rows_before_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.amplitude_rows_before_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

For 2 ≤ n ≤ d, the two coin-zero amplitude rows are t(1,1) and t(n−1,n−3), with t = 1/(√2)ⁿ. The signed coefficients with the common factor t removed obey the Hadamard update. A left shift adds the two previous coefficients at the same right count, and a right shift subtracts them at the preceding count. Localization supplies the initial coefficients at count zero. At positive time the final left shift forces r < n. The cycle sums coefficients with equal endpoints, and before collision each of the two sampled sites admits one count.

**Theorem 1.5 (Amplitude rows at the first collision).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.amplitude_rows_at_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.amplitude_rows_at_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

For d ≥ 2 and n = d+1, the rows are t(1+s,1−s) and t(d,d−2), with s = (−1)^(d−1). Counts 0 and d meet at x₀, while count 1 remains alone at x₁. The count-d contribution comes from d right shifts followed by one left shift and adds coherently.

**Theorem 1.6 (Mirror response before collision).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.mirror_equations_before_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.mirror_equations_before_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

For 2 ≤ n ≤ d, put q = 2ⁿ. The equations are qΔ₀ = 2X and qΔ₁ = 4(n−2)Z + 2(n−1)(n−3)X.

**Theorem 1.7 (Mirror response at the first collision).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.mirror_equations_at_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.mirror_equations_at_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

For d ≥ 2 and n = d+1 the equations are qΔ₀ = 4sZ and qΔ₁ = 4(d−1)Z + 2d(d−2)X.

**Theorem 1.8 (Inverse before collision).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.coinZX_from_edges_before_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.coinZX_from_edges_before_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

For 3 ≤ n ≤ d, compute X = qΔ₀/2 and then Z = (qΔ₁ − 2(n−1)(n−3)X)/(4(n−2)). The denominator of the Z formula vanishes at n = 2.

**Theorem 1.9 (Inverse at the first collision).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.coinZX_from_edges_at_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.coinZX_from_edges_at_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

For d ≥ 3 and n = d+1, compute Z = sqΔ₀/4 and then X = (qΔ₁ − 4(d−1)Z)/(2d(d−2)). The denominator of the X formula vanishes at d = 2.

**Theorem 1.10 (Maximizers before collision).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.equality_before_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.equality_before_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

For 3 ≤ n ≤ d, a unit coin attains the circular entanglement bound exactly when both sampled differences vanish. The response has rank two, and the maximizing rays satisfy c₁ = ±i c₀.

**Theorem 1.11 (Maximizers at the first collision).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.equality_at_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.equality_at_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

For d ≥ 3 and n = d+1, the two zero differences again characterize equality, and the maximizing rays are exactly the circular rays.

**Theorem 1.12 (Full response on four sites at step three).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.four_cycle_three_step_failure`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.four_cycle_three_step_failure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

The responses at x₀ and x₁ are (−1/2,0) and (1/2,0). The other responses vanish. Every response determinant is zero and the full response has rank one. A unit coin attains the bound exactly when Z = 0.

**Definition 1.13 (Circular-only extension at the four-site collision).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.claim`

*Formalization.* `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

The claim says that at step three on the four-site cycle, every unit coin attaining the entanglement of the reference circular coin cStar satisfies c₁ = i c₀ or c₁ = −i c₀.

**Theorem 1.14 (Refutation of the four-site extension).**

Lean statement: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.result`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emil K. F. Donkersloot; René Sondenheimer; Jan Sperling (2026). *Multipartite entanglement dynamics in quantum walks*. DOI: [10.48550/arXiv.2603.24679](https://doi.org/10.48550/arXiv.2603.24679). URL: <https://arxiv.org/abs/2603.24679v1>.

*Commentary.*

The real equal-weight unit coin (1,1)/√2 has Z = 0 and attains the bound by the rank-one characterization. It lies on neither circular ray, so the scoped claim is false.

## References

- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.amplitude_rows_at_collision`
- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.amplitude_rows_before_collision`
- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.claim`
- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.coinZX_from_edges_at_collision`
- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.coinZX_from_edges_before_collision`
- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.collisionPeriod`
- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.edgePosition`
- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.equality_at_collision`
- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.equality_before_collision`
- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.four_cycle_three_step_failure`
- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.mirrorDifference`
- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.mirror_equations_at_collision`
- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.mirror_equations_before_collision`
- Truth anchor: `D5/S3/Quantum/Walks/HadamardCycleEdgeReadouts.result`
- Dependency: [D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality](SymmetricCoinWalkEntanglementEquality.md)
