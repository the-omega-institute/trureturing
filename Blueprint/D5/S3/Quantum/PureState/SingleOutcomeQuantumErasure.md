# Single-outcome quantum erasure

## Abstract

Success probability at a prescribed conditional fringe visibility.

**Theorem 1.1 (Exact success probabilities and maximizing readouts).**

Lean statement: `D5/S3/Quantum/PureState/SingleOutcomeQuantumErasure.probability_visibility`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/SingleOutcomeQuantumErasure.probability_visibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Berthold-Georg Englert and János A. Bergou (2000). *Quantitative quantum erasure*. DOI: [10.1016/S0030-4018(99)00718-X](https://doi.org/10.1016/S0030-4018(99)00718-X). URL: <https://www.academia.edu/269448/Quantitative_Quantum_Erasure>.

*Acknowledgement.* Lane P. Hughston, Richard Jozsa and William K. Wootters (1993). *A complete classification of quantum ensembles having a given density matrix*. DOI: [10.1016/0375-9601(93)90880-9](https://doi.org/10.1016/0375-9601(93)90880-9). URL: <https://www.sciencedirect.com/science/article/pii/0375960193908809>.

*Acknowledgement.* Maciej Lewenstein and Anna Sanpera (1998). *Separability and entanglement of composite quantum systems*. DOI: [10.1103/PhysRevLett.80.2261](https://doi.org/10.1103/PhysRevLett.80.2261). URL: <https://arxiv.org/pdf/quant-ph/9707043#page=2>.

*Acknowledgement.* Matthias Jakob and János Bergou (2002). *Quantitative conditional quantum erasure in two-atom resonance fluorescence*. DOI: [10.1103/PhysRevA.66.062107](https://doi.org/10.1103/PhysRevA.66.062107). URL: <https://arxiv.org/pdf/quant-ph/0206200#page=6>.

*Commentary.*

Quantum Geometry §6.3 describes the unconditioned visibility g at equal path priors. Here the priors p and q are positive and sum to one. The two unit records have overlap magnitude 0 ≤ g < 1. Select the outcome of a rank-one projective readout in their two-dimensional span. Every such outcome has probability s > 0.

Rephase the right record so the overlap is g, absorbing the inverse phase into the right path basis. Set e₁ = rL and e₂ = (rR − g e₁)/√(1−g²). For the physical marker vector conj(a)e₁ + conj(b)e₂, with inner product linear in its second argument, the record overlaps with the marker bra are a and g a + √(1−g²)b. The two weighted amplitudes x and y multiply these overlaps by √p and √q. The selection probability is s = |x|² + |y|². In an ideal balanced port the phase scan reads |x + exp(iθ)y|²/(2s), so the conditional contrast is 2|x||y|/s = 2√(t(1−t)) for t = |x|²/s.

For target contrast v in [0,1], let d = √(1−v²), B = √(pq)gv, Δ = pq(1−g²), and t± = (1±d)/2. For each branch t the exact closed probability interval is [Δ/(h+B), Δ/(h−B)] with h = qt + p(1−t) and both denominators positive. Taking the union gives the full feasible set. The intervals intersect exactly when |p−q|d ≤ 2B. Their upper endpoints differ exactly when p ≠ q and v < 1, including orthogonal records and zero visibility.

The attained maximum is 2Δ/(1−|p−q|d−2B). Equality requires (p−q)(2t−1) = |p−q|d, so the larger prior receives the larger conditional population when those orderings are strict. Equal priors allow both branches, and full visibility merges them. For B > 0 equality also requires Re(conj(x)y) = |x||y| in this gauge. At B = 0 the probability is phase-independent.

The inverse-Gram identity gives Δ = q|x|² + p|y|² − 2√(pq)g Re(conj(x)y) for unit readout coordinates. For any s in a branch interval, choose c in [−1,1] with s(h−Bc) = Δ and set x = √(st), y = √(s(1−t))(c+i√(1−c²)). Solving the two triangular amplitude equations yields a and b. The identity forces |a|² + |b|² = 1, so the witness is a projective outcome. When B = 0, the interval is a singleton and the construction uses c = 0.

At full visibility with equal priors the maximum is (1+g)/2. For the book's equal-prior orthogonal records, (rL ± rR)/√2 gives opposite full-contrast fringes with probability 1/2 each. Every full-visibility phase has that probability. For orthogonal records with p = 3/4 and v = 0 the two path-only readouts give the entire set {1/4, 3/4}.

An ambient direction orthogonal to both records allows the probability to be scaled to any positive fraction of the maximum at unchanged visibility. For collinear unit records the visibility is fixed at 2√(pq), and the unit projector in the common record ray gives probability one. With a zero prior the visibility is zero for every positive outcome, and projection on the occupied record attains probability one. A zero-probability outcome has no normalized conditional state.

Englert and Bergou optimize probability-weighted visibility over a complete sorting in equations (30)–(31). The pure two-path optimum for that average is 2√(pq). HJW provides the ensemble realization setting. Lewenstein and Sanpera's Lemma 1 gives the inverse-density bound for a fixed pure target ray. Jakob and Bergou study partial filtering followed by conditional coincidence. Here the target specifies only visibility and the single projective outcome ranges over the effective record span.

## References

- Truth anchor: `D5/S3/Quantum/PureState/SingleOutcomeQuantumErasure.probability_visibility`
