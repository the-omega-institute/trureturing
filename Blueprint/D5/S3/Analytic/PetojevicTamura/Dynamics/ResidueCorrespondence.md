# Dyadic residues and balanced Collatz paths

## Abstract

Dyadic residues and balanced Collatz paths.

**Definition 1.1 (Parity label).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.parity`

*Formalization.* `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.parity` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every integer x, parity x is the Boolean decision that x has remainder 1 modulo 2.

**Definition 1.2 (Orientation swap).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.swap`

*Formalization.* `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.swap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every state s and Boolean b, swap s b is true exactly when s has level zero, its offset is odd, and b is true.

**Definition 1.3 (Base update).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.nextBase`

*Formalization.* `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.nextBase` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every state s, Boolean b, and integer x, nextBase s b x is x/2 for false b. For true b it is x/2 plus (s.offset + 1)/2 when swap s b holds and 3 times (x/2) plus 2 otherwise. Divisions are integer divisions.

**Definition 1.4 (Label word).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.labels`

*Formalization.* `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.labels` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every natural n, state s, and integer x, labels n s x is empty at n = 0. The successor word is parity x followed by the labels at length n from the state step s (parity x) and the corresponding nextBase.

**Definition 1.5 (Endpoint from an integer base).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.endpoint`

*Formalization.* `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.endpoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every natural n, state s, and integer x, endpoint n s x is s at n = 0. The successor endpoint uses the n-step endpoint from step s (parity x) at the corresponding nextBase.

**Theorem 1.6 (Word equality and residue equality).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.labels_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.labels_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every length n, signed state s, and integers x and y, the label words from x and y at s coincide exactly when x and y are congruent modulo 2 to the power n.

**Definition 1.7 (Labels from a residue).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.residueLabels`

*Formalization.* `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.residueLabels` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every natural n, state s, and residue in Fin (2 to the power n), residueLabels evaluates labels at the integer representative of that residue.

**Definition 1.8 (Bijection from residues to words).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.residueEquiv`

*Formalization.* `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.residueEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every natural n and state s, residueEquiv n s sends Fin (2 to the power n) bijectively to Boolean words indexed by Fin n, via residueLabels.

**Theorem 1.9 (Absorption and balanced coalescence).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.endpoint_absorbed_iff_balanced`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.endpoint_absorbed_iff_balanced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every natural n, signed integer d, and positive integers a and b with b = a + d, the n-step endpoint from state (0,d) and base a equals absorbed exactly when the nth shortcut iterates of a and b coincide and the two paths have equal odd-step counts.

**Definition 1.10 (Endpoint from a label word).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.follow`

*Formalization.* `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.follow` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every natural n, state s, and Boolean word w of length n, follow n s w returns s at length zero. At successor length it follows the tail of w from the state reached by its first Boolean label.

**Definition 1.11 (Canonical dyadic representative).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.residueOf`

*Formalization.* `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.residueOf` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every natural n and integer x, residueOf n x takes the nonnegative remainder of x modulo 2 to the power n as an element of Fin (2 to the power n).

**Definition 1.12 (Exceptional residues for a signed shift).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.exceptionalResidues`

*Formalization.* `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.exceptionalResidues` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every natural n and integer d, filter Fin (2 to the power n) to the representatives with a nonabsorbed n-step endpoint from state (0,d).

**Theorem 1.13 (Exceptional residues detect failed coalescence).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.mem_exceptionalResidues_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.mem_exceptionalResidues_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For every natural n, signed integer d, and positive integers a and b with b = a + d, the residue of a belongs to exceptionalResidues n d exactly when the pair fails to be balanced at n.

**Theorem 1.14 (Exceptional fraction equals survival).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.exceptional_fraction_eq_survival`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.exceptional_fraction_eq_survival` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

For all natural n and signed integer d, the cardinality of exceptionalResidues n d divided by 2 to the power n equals survival n (0,d).

The bijection with Boolean words of length n preserves the tested endpoint, so the fraction equals the binary path average.

**Theorem 1.15 (One exceptional-fraction bound for all shifts).**

Lean statement: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.uniform_exceptional_fraction_of_state_tail`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.uniform_exceptional_fraction_of_state_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Aleksandar Petojević; Shunya Tamura (2026). *Coalescence of orbits, natural density of invariant sets and primes for Collatz-type maps*. DOI: [10.48550/arXiv.2611.39424](https://doi.org/10.48550/arXiv.2611.39424). URL: <https://arxiv.org/abs/2611.39424v1>.

*Commentary.*

Given a real C at least zero satisfying the signed-state estimate in OriginalBridge for every state and t at least 1, and a positive real ε, there is a natural M at least 1 such that for every natural H and signed integer d of absolute value at most H, the exceptional residue fraction at n = b + M(b+1) is at most ε. Here b = 24 times Nat.clog 2 (H + 1).

Burn-in uses the same b for the entire signed interval. The exact residue fraction then transfers the common-depth survival estimate.

## References

- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.endpoint`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.endpoint_absorbed_iff_balanced`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.exceptionalResidues`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.exceptional_fraction_eq_survival`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.follow`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.labels`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.labels_eq_iff`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.mem_exceptionalResidues_iff`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.nextBase`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.parity`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.residueEquiv`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.residueLabels`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.residueOf`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.swap`
- Truth anchor: `D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence.uniform_exceptional_fraction_of_state_tail`
